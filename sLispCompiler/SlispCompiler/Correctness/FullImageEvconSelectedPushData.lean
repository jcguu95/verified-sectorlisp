import SlispCompiler.Correctness.FullImageRamReadWord
import SlispCompiler.Correctness.FullImageFreshGcRecursivePost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvconSelectedPushInstruction : SectorLisp.X86.FullCore.Instruction :=
  .core (.push (.memory ⟨some .di,none,0,.ds⟩))
def fullImageEvconSelectedPushArch (st : ArchitecturalState) :=
  SectorLisp.X86.FullCore.execute fullImageEvconSelectedPushInstruction 2 st

def fullImageEvconSelectedPushEA : EA16 := ⟨.di,0,.none⟩

def fullImageEvconSelectedPushAddress (st : ArchitecturalState) : Address :=
  operandAddress st none fullImageEvconSelectedPushEA

def fullImageEvconSelectedPushValue (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageEvconSelectedPushAddress st)

def fullImageEvconSelectedPushWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory
    (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2))
    (fullImageEvconSelectedPushValue st)

def fullImageEvconSelectedPushReads (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImageEvconSelectedPushAddress st)

def fullImageEvconSelectedPushWrites (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2))
    (fullImageEvconSelectedPushValue st)

/-- The frozen original DI source is read before the decremented-SP write.
Both effects follow actual RAM, rather than a supplied saved cdr. -/
theorem fullImage_evcon_selected_push_action (profiles : ExecutionData.Profiles)
    (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      (.push (.mem fullImageEvconSelectedPushEA)) st st.memory
      (fullImageEvconSelectedPushReads st ++ fullImageEvconSelectedPushWrites st)
      (fullImageEvconSelectedPushArch st) (fullImageEvconSelectedPushWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageEvconSelectedPushWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform
      (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.mem fullImageEvconSelectedPushEA : Operand .word))
      (fullImageEvconSelectedPushValue st) st.memory (fullImageEvconSelectedPushReads st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _
      (fullImageRam_readWord st.memory (fullImageEvconSelectedPushAddress st))
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory
      (fullImageEvconSelectedPushValue st) (fullImageEvconSelectedPushWrites st) out
      (fullImageEvconSelectedPushWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory
        (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2))
        (fullImageEvconSelectedPushValue st))
  have data := StackBus.PushOperand.apply st out st.memory st.memory
    (fullImageEvconSelectedPushWorld st) (.mem fullImageEvconSelectedPushEA)
    (fullImageEvconSelectedPushValue st) (fullImageEvconSelectedPushReads st)
    (fullImageEvconSelectedPushWrites st) read push
  simpa [ExecutionData.advance,ControlFlow.nextIP,fullImageEvconSelectedPushArch,fullImageEvconSelectedPushInstruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,
    fullImageEvconSelectedPushWorld,fullImageEvconSelectedPushValue,fullImageEvconSelectedPushAddress,
    fullImageEvconSelectedPushEA,operandAddress,effectiveOffset,EA16.defaultSegment,
    SectorLisp.X86.readOperand,SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,
    SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 2) _ _ _ _ _ _ data)

/-- One actual epoch witness contains every operand-read cycle followed by
every stack-write cycle, including odd-address splits. -/
theorem fullImage_evcon_selected_push_epoch {before : ExecutionPhases.State Memory}
    {inputs : Inputs} (phase : before.phase = .data)
    (noReset : inputs.reset = false) (owner : before.bus.machine.busOwner = .cpu)
    (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageEvconSelectedPushReads before.bus.machine.arch) ++
       fullImageGcReadEpochEvents (fullImageEvconSelectedPushWrites before.bus.machine.arch))
      (fullImageEvconSelectedPushReads before.bus.machine.arch ++
       fullImageEvconSelectedPushWrites before.bus.machine.arch)
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus
        (fullImageEvconSelectedPushWorld before.bus.machine.arch),
        fullImageEvconSelectedPushWorld before.bus.machine.arch⟩ inputs := by
  have read := fullImageRam_read_epoch
    (fullImageEvconSelectedPushAddress before.bus.machine.arch)
    phase noReset owner idle noGrant coherent
  have write := fullImageRam_write_epoch
    (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss)
      (before.bus.machine.arch.regs .sp-2))
    (fullImageEvconSelectedPushValue before.bus.machine.arch)
    phase noReset owner idle noGrant
  rw [coherent] at write
  exact fullImageGcEpoch_append read write


end SlispCompiler.Correctness
