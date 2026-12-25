import SlispCompiler.Correctness.FullImageGcRepStart
import SectorLisp.X86.ForwardBytes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcMovsbBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  let value := st.memory (StringData.sourceTarget st none)
  [.readByte (.memory (StringData.sourceTarget st none)) value,
   .writeByte (.memory (StringData.destinationTarget st)) value]

/-- The compiler's shared-state MOVSB data function is realized by actual
RAM read/write responses in the general 8086 string bus relation. This does
not yet assert the outer controller's per-beat arbitration epoch. -/
theorem fullImageGcMovsb_ram_iteration (st : ArchitecturalState)
    (forward : st.flags.direction = false) :
    StringBus.Iteration OperandBus.ramPlatform none .movs .byte st st.memory
      (fullImageGcMovsbBeats st) (SectorLisp.X86.movsbData st)
      (SectorLisp.X86.movsbData st).memory := by
  let value := st.memory (StringData.sourceTarget st none)
  let stored := SectorLisp.X86.storeByte st.memory (StringData.destinationTarget st) value
  have read : OperandBus.Read OperandBus.ramPlatform st (width := .byte)
      (.memory (StringData.sourceTarget st none)) value st.memory
      [.readByte (.memory (StringData.sourceTarget st none)) value] st.memory :=
    OperandBus.Read.byteMemory (platform := OperandBus.ramPlatform) _ _ _ _
      (BusAccess.RamStep.readByte _ _)
  have write : OperandBus.Write OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) (width := .byte)
      (.memory (StringData.destinationTarget st)) value st.memory
      [.writeByte (.memory (StringData.destinationTarget st)) value]
      (OperandBus.refresh OperandBus.ramPlatform
        (OperandBus.refresh OperandBus.ramPlatform st st.memory) stored) stored :=
    OperandBus.Write.byteMemory (platform := OperandBus.ramPlatform) _ _ _ _
      (BusAccess.RamStep.writeByte _ _ _)
  simpa [fullImageGcMovsbBeats,SectorLisp.X86.movsbData,value,stored,
    OperandBus.refresh,OperandBus.ramPlatform,StringData.finishIteration,
    StringData.updateIndices,StringData.nextIndex,StringData.elementSize,
    SectorLisp.X86.setMemory,SectorLisp.X86.setReg,forward,
    StringData.sourceTarget,StringData.destinationTarget] using
    (StringBus.Iteration.movs (platform := OperandBus.ramPlatform) (selected := none)
      .byte st _ value st.memory st.memory stored _ _ read write)

/-- One nonzero CX iteration decrements the same shared register and derives
continuation from that actual count. Neither its memory result nor its bus
responses are selected by an expected Lisp output. -/
theorem fullImageGcMovsb_ram_repeat (st : ArchitecturalState)
    (forward : st.flags.direction = false) (nonempty : st.regs .cx ≠ 0) :
    StringBus.RepeatStep OperandBus.ramPlatform none .f3 .movs .byte st st.memory
      (fullImageGcMovsbBeats st)
      (SectorLisp.X86.setReg (SectorLisp.X86.movsbData st) .cx (st.regs .cx-1))
      (SectorLisp.X86.movsbData st).memory ((st.regs .cx-1) != 0) := by
  have cx : (SectorLisp.X86.movsbData st).regs .cx = st.regs .cx := by
    simp [SectorLisp.X86.movsbData,SectorLisp.X86.setReg,SectorLisp.X86.setMemory]
  simpa only [StringData.decrementRepeatCount,cx] using
    (StringBus.RepeatStep.iteration (platform := OperandBus.ramPlatform)
      (selected := none) (repeatKind := .f3) (operation := .movs) (width := .byte)
      st (SectorLisp.X86.movsbData st) st.memory (SectorLisp.X86.movsbData st).memory
      (fullImageGcMovsbBeats st) ((st.regs .cx-1) != 0) nonempty
      (fullImageGcMovsb_ram_iteration st forward)
      (by simp [StringData.repeatContinues,StringData.decrementRepeatCount,
        SectorLisp.X86.setReg,cx]))

end SlispCompiler.Correctness
