import SlispCompiler.Correctness.FullImageRamReadWord
import SectorLisp.X86.InterruptData

/- Real ordered RAM interrupt entry, including both word alignments.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

namespace FullImageInterruptEntry

def initial (st : ArchitecturalState) (vector : Byte) : InterruptBus.Frame Memory :=
  InterruptBus.start st st.memory (.internal vector) st.ip

def flagsWorld (st : ArchitecturalState) (image : Word) : Memory :=
  SectorLisp.X86.write16 st.memory (InterruptBus.stackAddress st) image

def savedFlags (st : ArchitecturalState) (vector : Byte) (image : Word) : InterruptBus.Frame Memory :=
  InterruptBus.afterPush OperandBus.ramPlatform (initial st vector) (flagsWorld st image) .disableControl

def disabled (st : ArchitecturalState) (vector : Byte) (image : Word) : InterruptBus.Frame Memory :=
  InterruptBus.disableControl (savedFlags st vector image)

def csWorld (st : ArchitecturalState) (vector : Byte) (image : Word) : Memory :=
  SectorLisp.X86.write16 (disabled st vector image).world
    (InterruptBus.stackAddress (disabled st vector image).arch) (st.segments .cs)

def savedCS (st : ArchitecturalState) (vector : Byte) (image : Word) : InterruptBus.Frame Memory :=
  InterruptBus.afterPush OperandBus.ramPlatform (disabled st vector image) (csWorld st vector image) .loadCS

def targetCS (st : ArchitecturalState) (vector : Byte) (image : Word) : Word :=
  SectorLisp.X86.read16 (savedCS st vector image).world
    (InterruptBus.vectorAddress (savedCS st vector image).context+2)

def loadedCS (st : ArchitecturalState) (vector : Byte) (image : Word) : InterruptBus.Frame Memory :=
  InterruptBus.afterReadCS OperandBus.ramPlatform (savedCS st vector image) (targetCS st vector image)
    (savedCS st vector image).world

def ipWorld (st : ArchitecturalState) (vector : Byte) (image : Word) : Memory :=
  SectorLisp.X86.write16 (loadedCS st vector image).world
    (InterruptBus.stackAddress (loadedCS st vector image).arch) st.ip

def savedIP (st : ArchitecturalState) (vector : Byte) (image : Word) : InterruptBus.Frame Memory :=
  InterruptBus.afterPush OperandBus.ramPlatform (loadedCS st vector image) (ipWorld st vector image) .loadIP

def targetIP (st : ArchitecturalState) (vector : Byte) (image : Word) : Word :=
  SectorLisp.X86.read16 (savedIP st vector image).world
    (InterruptBus.vectorAddress (savedIP st vector image).context)

def completed (st : ArchitecturalState) (vector : Byte) (image : Word) : InterruptBus.Frame Memory :=
  InterruptBus.afterReadIP OperandBus.ramPlatform (savedIP st vector image) (targetIP st vector image)
    (savedIP st vector image).world

def flagsBeats (st : ArchitecturalState) (image : Word) := fullImageRamWriteBeats (InterruptBus.stackAddress st) image

def csBeats (st : ArchitecturalState) (vector : Byte) (image : Word) :=
  fullImageRamWriteBeats (InterruptBus.stackAddress (disabled st vector image).arch) (st.segments .cs)

def vectorCSBeats (st : ArchitecturalState) (vector : Byte) (image : Word) :=
  fullImageRamReadBeats (savedCS st vector image).world (InterruptBus.vectorAddress (savedCS st vector image).context+2)

def ipBeats (st : ArchitecturalState) (vector : Byte) (image : Word) :=
  fullImageRamWriteBeats (InterruptBus.stackAddress (loadedCS st vector image).arch) st.ip

def vectorIPBeats (st : ArchitecturalState) (vector : Byte) (image : Word) :=
  fullImageRamReadBeats (savedIP st vector image).world (InterruptBus.vectorAddress (savedIP st vector image).context)

theorem save_flags (st : ArchitecturalState) (vector : Byte) (image : Word)
    (valid : FlagsImage.Encodes st.flags image) :
    InterruptBus.Step OperandBus.ramPlatform (initial st vector) (flagsBeats st image) (savedFlags st vector image) :=
  .saveFlags _ image _ _ rfl valid (fullImageRam_writeWord st.memory (InterruptBus.stackAddress st) image)

theorem disable_flags (st : ArchitecturalState) (vector : Byte) (image : Word) :
    InterruptBus.Step OperandBus.ramPlatform (savedFlags st vector image) [] (disabled st vector image) :=
  .disableControl _ rfl

theorem save_cs (st : ArchitecturalState) (vector : Byte) (image : Word) :
    InterruptBus.Step OperandBus.ramPlatform (disabled st vector image) (csBeats st vector image) (savedCS st vector image) :=
  .saveCS _ _ _ rfl (fullImageRam_writeWord (disabled st vector image).world (InterruptBus.stackAddress (disabled st vector image).arch) (st.segments .cs))

theorem load_cs (st : ArchitecturalState) (vector : Byte) (image : Word) :
    InterruptBus.Step OperandBus.ramPlatform (savedCS st vector image) (vectorCSBeats st vector image) (loadedCS st vector image) :=
  .loadCS _ _ _ _ rfl (fullImageRam_readWord (savedCS st vector image).world (InterruptBus.vectorAddress (savedCS st vector image).context+2))

theorem save_ip (st : ArchitecturalState) (vector : Byte) (image : Word) :
    InterruptBus.Step OperandBus.ramPlatform (loadedCS st vector image) (ipBeats st vector image) (savedIP st vector image) :=
  .saveIP _ _ _ rfl (fullImageRam_writeWord (loadedCS st vector image).world (InterruptBus.stackAddress (loadedCS st vector image).arch) st.ip)

theorem load_ip (st : ArchitecturalState) (vector : Byte) (image : Word) :
    InterruptBus.Step OperandBus.ramPlatform (savedIP st vector image) (vectorIPBeats st vector image) (completed st vector image) :=
  .loadIP _ _ _ _ rfl (fullImageRam_readWord (savedIP st vector image).world (InterruptBus.vectorAddress (savedIP st vector image).context))

theorem steps (st : ArchitecturalState) (vector : Byte) (image : Word) (valid : FlagsImage.Encodes st.flags image) :
    InterruptBus.Steps OperandBus.ramPlatform (initial st vector)
      (flagsBeats st image ++ [] ++ csBeats st vector image ++ vectorCSBeats st vector image ++ ipBeats st vector image ++ vectorIPBeats st vector image)
      (completed st vector image) := by
  simpa only [List.append_assoc,List.append_nil,List.nil_append] using InterruptBus.Steps.next (save_flags st vector image valid) (.next (disable_flags st vector image) (.next (save_cs st vector image) (.next (load_cs st vector image) (.next (save_ip st vector image) (.next (load_ip st vector image) (.refl _))))))

theorem completed_phase (st : ArchitecturalState) (vector : Byte) (image : Word) :
    (completed st vector image).phase=.completed := rfl

theorem completed_world (st : ArchitecturalState) (vector : Byte) (image : Word) :
    (completed st vector image).world=(completed st vector image).arch.memory := rfl

end FullImageInterruptEntry
end SlispCompiler.Correctness
