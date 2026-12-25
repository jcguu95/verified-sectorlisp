import SlispCompiler.Correctness.FullImageRamWriteWord
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageConsStoreEA (second : Bool) : EA16 := if second then ⟨.bxdi,0,.none⟩ else ⟨.di,0,.none⟩
def fullImageConsStoreReg (second : Bool) : SectorLisp.X86.Reg := if second then .ax else .cx
def fullImageConsStoreAddress (second : Bool) (st : ArchitecturalState) : Address :=
  operandAddress st none (fullImageConsStoreEA second)
def fullImageConsStoreWorld (second : Bool) (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageConsStoreAddress second st) (st.regs (fullImageConsStoreReg second))
def fullImageConsStoreBeats (second : Bool) (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageConsStoreAddress second st) (st.regs (fullImageConsStoreReg second))
def fullImageConsStoreInstruction (second : Bool) : SectorLisp.X86.RuntimeCore.Instruction :=
  if second then nativeConsAllocationSecondStoreInstruction else nativeConsAllocationFirstStoreInstruction
def fullImageConsStoreArch (second : Bool) (st : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (fullImageConsStoreInstruction second) 2 st

/-- Both frozen destinations and source registers are the original instruction
snapshot. Every actual word/byte write follows the RAM platform. -/
theorem fullImageCons_store_action (second : Bool) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      (.mov .word (.mem (fullImageConsStoreEA second)) (.operand (.reg (fullImageConsStoreReg second))))
      st st.memory (fullImageConsStoreBeats second st) (fullImageConsStoreArch second st) (fullImageConsStoreWorld second st) := by
  let out := OperandBus.refresh OperandBus.ramPlatform st (fullImageConsStoreWorld second st)
  have source : TransferBus.SourceRead OperandBus.ramPlatform st none
      (.operand (.reg (fullImageConsStoreReg second)) : Source .word)
      (st.regs (fullImageConsStoreReg second)) st.memory [] st.memory := TransferBus.SourceRead.operand (.reg (fullImageConsStoreReg second) : Operand .word)
    (st.regs (fullImageConsStoreReg second)) st.memory st.memory []
    (OperandBus.Read.wordRegister (fullImageConsStoreReg second) st.memory)
  have write : OperandBus.Write OperandBus.ramPlatform (OperandBus.refresh OperandBus.ramPlatform st st.memory)
      (OperandBus.freeze st none (.mem (fullImageConsStoreEA second) : Operand .word))
      (st.regs (fullImageConsStoreReg second)) st.memory (fullImageConsStoreBeats second st) out (fullImageConsStoreWorld second st) :=
    OperandBus.Write.wordMemory _ _ _ _ _
      (fullImageRam_writeWord st.memory (fullImageConsStoreAddress second st) (st.regs (fullImageConsStoreReg second)))
  have data := TransferBus.Action.mov .word st (.mem (fullImageConsStoreEA second))
    (.operand (.reg (fullImageConsStoreReg second))) (st.regs (fullImageConsStoreReg second))
    st.memory st.memory (fullImageConsStoreWorld second st) [] (fullImageConsStoreBeats second st) out trivial source write
  have action := ExecutionData.Action.transfer (profiles := profiles) (length := 2) _ _ _ _ _ _ data
  cases second <;>
    simpa [fullImageConsStoreArch,fullImageConsStoreInstruction,fullImageConsStoreEA,fullImageConsStoreReg,
      nativeConsAllocationFirstStoreInstruction,nativeConsAllocationSecondStoreInstruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.storeWord,SectorLisp.X86.writeOperand,SectorLisp.X86.readOperand,
      SectorLisp.X86.effectiveOffset,SectorLisp.X86.setMemory,SectorLisp.X86.setIp,
      fullImageConsStoreWorld,fullImageConsStoreAddress,operandAddress,effectiveOffset,EA16.defaultSegment,
      out,OperandBus.refresh,OperandBus.ramPlatform,ExecutionData.advance,ControlFlow.nextIP] using action

theorem fullImageCons_store_epoch (second : Bool) {before : ExecutionPhases.State Memory} {inputs : Inputs}
    (phase : before.phase = .data) (noReset : inputs.reset = false) (owner : before.bus.machine.busOwner = .cpu)
    (idle : before.bus.cycleActive = false) (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageConsStoreBeats second before.bus.machine.arch))
      (fullImageConsStoreBeats second before.bus.machine.arch)
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus (fullImageConsStoreWorld second before.bus.machine.arch),
        fullImageConsStoreWorld second before.bus.machine.arch⟩ inputs := by
  have actual := fullImageRam_write_epoch (fullImageConsStoreAddress second before.bus.machine.arch)
    (before.bus.machine.arch.regs (fullImageConsStoreReg second)) phase noReset owner idle noGrant
  rw [coherent] at actual
  exact actual

end SlispCompiler.Correctness
