import SlispCompiler.Correctness.FullImageKeyboardCursorStoreRam
import SlispCompiler.Correctness.FullImageGetTokenTerminateReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual MOV [DI],BH writes one RAM byte and preserves registers/flags.
aided by Muse Spark and Codex. -/
def fullImageRead22NulDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.mov .byte (.mem ⟨.di,0,.none⟩) (.operand (.reg .bh))
  formValid:=by decide,length:=2,remaining:=[] }
def fullImageRead22NulAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ds) (st.regs .di)
def fullImageRead22NulWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.storeByte st.memory (fullImageRead22NulAddress st) (SectorLisp.X86.readByteReg st .bh)
def fullImageRead22NulBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  [.writeByte (.memory (fullImageRead22NulAddress st)) (SectorLisp.X86.readByteReg st .bh)]
def fullImageRead22NulArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (OperandBus.refresh OperandBus.ramPlatform st (fullImageRead22NulWorld st)) 2

theorem fullImage_read22_nul_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageRead22NulDecoded.instruction st st.memory
      (fullImageRead22NulBeats st) (fullImageRead22NulArch st) (fullImageRead22NulWorld st) := by
  have address : OperandBus.freeze st none (.mem ⟨.di,0,.none⟩ : Operand .byte)=.memory (fullImageRead22NulAddress st) := by
    simp [OperandBus.freeze,operandAddress,effectiveOffset,EA16.defaultSegment,fullImageRead22NulAddress]
  have write : OperandBus.Write OperandBus.ramPlatform (OperandBus.refresh OperandBus.ramPlatform st st.memory)
      (OperandBus.freeze st none (.mem ⟨.di,0,.none⟩ : Operand .byte)) (SectorLisp.X86.readByteReg st .bh) st.memory
      (fullImageRead22NulBeats st) (OperandBus.refresh OperandBus.ramPlatform st (fullImageRead22NulWorld st)) (fullImageRead22NulWorld st) := by
    rw [address]
    exact OperandBus.Write.byteMemory _ _ _ _ (BusAccess.RamStep.writeByte _ _ _)
  simpa only [List.nil_append,fullImageRead22NulDecoded,fullImageRead22NulArch] using ExecutionData.Action.transfer
    (profiles:=profiles) (length:=2) _ _ _ _ _ _
    (TransferBus.Action.mov .byte st (.mem ⟨.di,0,.none⟩) (.operand (.reg .bh)) (SectorLisp.X86.readByteReg st .bh)
      st.memory st.memory (fullImageRead22NulWorld st) [] (fullImageRead22NulBeats st)
      (OperandBus.refresh OperandBus.ramPlatform st (fullImageRead22NulWorld st)) trivial
      (TransferBus.SourceRead.operand (.reg .bh : Operand .byte) _ _ _ [] (OperandBus.Read.byteRegister .bh st.memory)) write)

theorem fullImage_read22_nul_arch (st : ArchitecturalState) : fullImageRead22NulArch st=SectorLisp.X86.getTokenTerminate st := by
  simp [fullImageRead22NulArch,fullImageRead22NulWorld,fullImageRead22NulAddress,ExecutionData.advance,ControlFlow.nextIP,
    OperandBus.refresh,OperandBus.ramPlatform,SectorLisp.X86.getTokenTerminate,SectorLisp.X86.getTokenSiteInstruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.byteMoveData,SectorLisp.X86.RuntimeCore.readByteSource,
    SectorLisp.X86.readByteLocation,SectorLisp.X86.writeByteLocation,SectorLisp.X86.effectiveOffset,
    SectorLisp.X86.setMemory,SectorLisp.X86.setIp]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_action
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_arch
