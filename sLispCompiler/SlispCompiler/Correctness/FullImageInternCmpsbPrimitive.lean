import SlispCompiler.Correctness.FullImageCmpAlAction
import SlispCompiler.Correctness.FullImageGcStackRead
import SectorLisp.Intel8086.StringBus
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- CMPSB reads real DS:SI and ES:DI bytes, subtracts source minus destination,
changes six flags and both indices, and never writes either operand.
Aided by Muse Spark and Codex. -/
def fullImageInternCmpsbBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  [.readByte (.memory (StringData.sourceTarget st none)) (st.memory (StringData.sourceTarget st none)),
   .readByte (.memory (StringData.destinationTarget st)) (st.memory (StringData.destinationTarget st))]
theorem fullImage_intern_cmpsb_finish (st : ArchitecturalState) (forward : st.flags.direction=false) :
    StringData.finishIteration .cmps .byte st (st.memory (StringData.sourceTarget st none))
      (st.memory (StringData.destinationTarget st))=SectorLisp.X86.cmpsbData st := by
  have flags := fullImage_cmp_byte_flags (st.memory (StringData.sourceTarget st none))
    (st.memory (StringData.destinationTarget st)) st.flags
  change Arithmetic.carryFlags .byte .sbb (st.memory (StringData.sourceTarget st none))
    (st.memory (StringData.destinationTarget st)) {st.flags with carry:=false}=_ at flags
  simp only [StringData.finishIteration]
  rw [flags]
  simp [StringData.updateIndices,StringData.nextIndex,StringData.elementSize,StringData.sourceTarget,
    StringData.destinationTarget,SectorLisp.X86.cmpsbData,SectorLisp.X86.stringDelta,SectorLisp.X86.setFlags,forward]

theorem fullImage_intern_cmpsb_ram_iteration (st : ArchitecturalState) (forward : st.flags.direction=false) :
    StringBus.Iteration OperandBus.ramPlatform none .cmps .byte st st.memory
      (fullImageInternCmpsbBeats st) (SectorLisp.X86.cmpsbData st) st.memory := by
  have source : OperandBus.Read OperandBus.ramPlatform st (width:=.byte) (.memory (StringData.sourceTarget st none))
      (st.memory (StringData.sourceTarget st none)) st.memory
      [.readByte (.memory (StringData.sourceTarget st none)) (st.memory (StringData.sourceTarget st none))] st.memory :=
    OperandBus.Read.byteMemory (platform:=OperandBus.ramPlatform) _ _ _ _ (BusAccess.RamStep.readByte _ _)
  have destination : OperandBus.Read OperandBus.ramPlatform st (width:=.byte) (.memory (StringData.destinationTarget st))
      (st.memory (StringData.destinationTarget st)) st.memory
      [.readByte (.memory (StringData.destinationTarget st)) (st.memory (StringData.destinationTarget st))] st.memory :=
    OperandBus.Read.byteMemory (platform:=OperandBus.ramPlatform) _ _ _ _ (BusAccess.RamStep.readByte _ _)
  have body := StringBus.Iteration.cmps .byte st _ _ st.memory st.memory st.memory _ _ source destination
  have refreshed : OperandBus.refresh OperandBus.ramPlatform st st.memory=st := rfl
  rw [refreshed,fullImage_intern_cmpsb_finish st forward] at body
  exact body

theorem fullImage_intern_cmpsb_ram_repeat (st : ArchitecturalState) (forward : st.flags.direction=false)
    (nonempty : st.regs .cx≠0) :
    StringBus.RepeatStep OperandBus.ramPlatform none .f3 .cmps .byte st st.memory
      (fullImageInternCmpsbBeats st) (SectorLisp.X86.setReg (SectorLisp.X86.cmpsbData st) .cx (st.regs .cx-1)) st.memory
      (((st.regs .cx-1)!=0) && (SectorLisp.X86.cmpsbData st).flags.zero) := by
  have cx : (SectorLisp.X86.cmpsbData st).regs .cx=st.regs .cx := by
    simp [SectorLisp.X86.cmpsbData,SectorLisp.X86.setFlags,SectorLisp.X86.setReg]
  simpa only [StringData.decrementRepeatCount,cx] using
    (StringBus.RepeatStep.iteration (platform:=OperandBus.ramPlatform) (selected:=none)
      (repeatKind:=.f3) (operation:=.cmps) (width:=.byte) st (SectorLisp.X86.cmpsbData st)
      st.memory st.memory (fullImageInternCmpsbBeats st) _ nonempty
      (fullImage_intern_cmpsb_ram_iteration st forward)
      (by simp [StringData.repeatContinues,StringData.decrementRepeatCount,SectorLisp.X86.setReg,cx]))

theorem fullImage_intern_cmpsb_ram_epoch {before : ExecutionPhases.State Memory} {inputs : Inputs}
    (phase : before.phase=.data) (noReset : inputs.reset=false) (owner : before.bus.machine.busOwner=.cpu)
    (idle : before.bus.cycleActive=false) (noGrant : BusControl.grantDecision before.bus inputs.hold=none)
    (coherent : before.world=before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageInternCmpsbBeats before.bus.machine.arch))
      (fullImageInternCmpsbBeats before.bus.machine.arch) before inputs := by
  have source : BusAccess.RamStep before.world
      (.readByte (.memory (StringData.sourceTarget before.bus.machine.arch none))
        (before.bus.machine.arch.memory (StringData.sourceTarget before.bus.machine.arch none))) before.world := by
    rw [coherent];exact BusAccess.RamStep.readByte _ _
  have destination : BusAccess.RamStep before.world
      (.readByte (.memory (StringData.destinationTarget before.bus.machine.arch))
        (before.bus.machine.arch.memory (StringData.destinationTarget before.bus.machine.arch))) before.world := by
    rw [coherent];exact BusAccess.RamStep.readByte _ _
  simpa [fullImageGcReadEpochEvents,fullImageInternCmpsbBeats] using
    fullImageGcEpoch_append (fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent source)
      (fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent destination)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_finish
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_ram_iteration
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_ram_repeat
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_ram_epoch
