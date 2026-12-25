import SlispCompiler.Correctness.FullImageInterruptFlagsBridge

/- Three real ordered IRET stack reads; no saved-word result is assumed.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

namespace FullImageIret

def initial (st : ArchitecturalState) : IretBus.Frame Memory := IretBus.start st st.memory

def ipValue (st : ArchitecturalState) := SectorLisp.X86.read16 (initial st).world (IretBus.stackAddress (initial st).arch)
def ipBeats (st : ArchitecturalState) := fullImageRamReadBeats (initial st).world (IretBus.stackAddress (initial st).arch)
def poppedIP (st : ArchitecturalState) := IretBus.afterReadIP OperandBus.ramPlatform (initial st) (ipValue st) st.memory

def csValue (st : ArchitecturalState) := SectorLisp.X86.read16 (poppedIP st).world (IretBus.stackAddress (poppedIP st).arch)
def csBeats (st : ArchitecturalState) := fullImageRamReadBeats (poppedIP st).world (IretBus.stackAddress (poppedIP st).arch)
def poppedCS (st : ArchitecturalState) := IretBus.afterReadCS OperandBus.ramPlatform (poppedIP st) (csValue st) st.memory

def flagsValue (st : ArchitecturalState) := SectorLisp.X86.read16 (poppedCS st).world (IretBus.stackAddress (poppedCS st).arch)
def flagsBeats (st : ArchitecturalState) := fullImageRamReadBeats (poppedCS st).world (IretBus.stackAddress (poppedCS st).arch)
def completed (st : ArchitecturalState) := IretBus.afterReadFlags OperandBus.ramPlatform (poppedCS st) (flagsValue st) st.memory

def beats (st : ArchitecturalState) := ipBeats st ++ csBeats st ++ flagsBeats st

theorem load_ip (st : ArchitecturalState) :
    IretBus.Step OperandBus.ramPlatform (initial st) (ipBeats st) (poppedIP st) :=
  .loadIP _ _ _ _ rfl (fullImageRam_readWord (initial st).world (IretBus.stackAddress (initial st).arch))

theorem load_cs (st : ArchitecturalState) :
    IretBus.Step OperandBus.ramPlatform (poppedIP st) (csBeats st) (poppedCS st) :=
  .loadCS _ _ _ _ rfl (fullImageRam_readWord (poppedIP st).world (IretBus.stackAddress (poppedIP st).arch))

theorem load_flags (st : ArchitecturalState) :
    IretBus.Step OperandBus.ramPlatform (poppedCS st) (flagsBeats st) (completed st) :=
  .loadFlags _ _ _ _ rfl (fullImageRam_readWord (poppedCS st).world (IretBus.stackAddress (poppedCS st).arch))

theorem steps (st : ArchitecturalState) :
    IretBus.Steps OperandBus.ramPlatform (initial st) 3 (beats st) (completed st) := by
  simpa only [beats,List.append_assoc,List.append_nil] using
    IretBus.Steps.next (load_ip st) (.next (load_cs st) (.next (load_flags st) (.refl _)))

theorem action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 .iret st st.memory (beats st) (completed st).arch st.memory :=
  .iret _ _ _ _ _ ⟨completed st,3,steps st,rfl,rfl,rfl⟩

theorem completed_arch (st : ArchitecturalState) :
    (completed st).arch=SectorLisp.X86.iretData st := by
  simp [completed,flagsValue,poppedCS,csValue,poppedIP,ipValue,initial,IretBus.start,
    IretBus.afterReadIP,IretBus.afterReadCS,IretBus.afterReadFlags,IretBus.stackAddress,IretBus.advanceStack,
    OperandBus.refresh,OperandBus.ramPlatform,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.iretData,
    SectorLisp.X86.loadWord,fullImage_interrupt_flags_decode,BitVec.add_assoc]
  funext reg;by_cases stack : reg=.sp <;> simp [stack]

end FullImageIret
end SlispCompiler.Correctness
