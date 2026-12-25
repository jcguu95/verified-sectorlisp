import SlispCompiler.Correctness.FullImageGcFreshPushData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcFreshMovEA : EA16 := ⟨.di,0,.none⟩

def fullImageGcFreshMovAddress (st : ArchitecturalState) : Address :=
  operandAddress st none fullImageGcFreshMovEA

def fullImageGcFreshMovValue (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageGcFreshMovAddress st)

def fullImageGcFreshMovBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImageGcFreshMovAddress st)

/-- Actual source RAM is read and then written to DI; the same data action
produces the raw310 Core state without changing the external world. -/
theorem fullImageGc_fresh_mov_action (profiles : ExecutionData.Profiles)
    (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      (.mov .word (.reg .di) (.operand (.mem fullImageGcFreshMovEA)))
      st st.memory (fullImageGcFreshMovBeats st) (gcFresh310After st) st.memory := by
  let out := SectorLisp.X86.setReg st .di (fullImageGcFreshMovValue st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem fullImageGcFreshMovEA : Operand .word))
      (fullImageGcFreshMovValue st) st.memory (fullImageGcFreshMovBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _
      (fullImageRam_readWord st.memory (fullImageGcFreshMovAddress st))
  have source := TransferBus.SourceRead.operand (.mem fullImageGcFreshMovEA : Operand .word)
    (fullImageGcFreshMovValue st) st.memory st.memory (fullImageGcFreshMovBeats st) read
  have write : OperandBus.Write OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory)
      (OperandBus.freeze st none (.reg .di : Operand .word))
      (fullImageGcFreshMovValue st) st.memory [] out st.memory :=
    OperandBus.Write.wordRegister .di (fullImageGcFreshMovValue st) st.memory
  have data := TransferBus.Action.mov .word st (.reg .di)
    (.operand (.mem fullImageGcFreshMovEA)) (fullImageGcFreshMovValue st)
    st.memory st.memory st.memory (fullImageGcFreshMovBeats st) [] out trivial source write
  simpa [ExecutionData.advance,ControlFlow.nextIP,gcFresh310After,gcFresh310Instruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
    out,OperandBus.ramPlatform,OperandBus.refresh,
    fullImageGcFreshMovValue,fullImageGcFreshMovAddress,fullImageGcFreshMovEA,
    operandAddress,effectiveOffset,EA16.defaultSegment,SectorLisp.X86.readOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,SectorLisp.X86.writeOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp] using
    (ExecutionData.Action.transfer (profiles := profiles) (length := 2) _ _ _ _ _ _ data)

theorem fullImageGc_fresh_mov_epoch {before : ExecutionPhases.State Memory}
    {inputs : Inputs} (phase : before.phase = .data)
    (noReset : inputs.reset = false) (owner : before.bus.machine.busOwner = .cpu)
    (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageGcFreshMovBeats before.bus.machine.arch))
      (fullImageGcFreshMovBeats before.bus.machine.arch) before inputs :=
  fullImageRam_read_epoch (fullImageGcFreshMovAddress before.bus.machine.arch)
    phase noReset owner idle noGrant coherent

end SlispCompiler.Correctness
