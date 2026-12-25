import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullPatchedRuntime
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshTwoRead

/- Actual MOV126 reads the original DS:SI head; aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePrintCellHeadEA : EA16 := ⟨.si,0,.none⟩
def fullImagePrintCellHeadReg : Reg := .si
def fullImagePrintCellHeadSite : SectorLisp.X86.PrintListSite := .head
def fullImagePrintCellHeadCursor : Word := 126
def fullImagePrintCellHeadWord : Word := 0x348b
def fullImagePrintCellHeadAddress (st : ArchitecturalState) : Address := operandAddress st none (fullImagePrintCellHeadEA)
def fullImagePrintCellHeadValue (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImagePrintCellHeadAddress st)
def fullImagePrintCellHeadBeats (st : ArchitecturalState) := fullImageRamReadBeats st.memory (fullImagePrintCellHeadAddress st)
def fullImagePrintCellHeadArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st (fullImagePrintCellHeadReg) (fullImagePrintCellHeadValue st)) 2

def fullImagePrintCellHeadDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg (fullImagePrintCellHeadReg)) (.operand (.mem (fullImagePrintCellHeadEA)))
  formValid := by decide,length := 2,remaining := [] }

theorem fullImage_print_cell_head_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImagePrintCellHeadDecoded).instruction st st.memory
      (fullImagePrintCellHeadBeats st) (fullImagePrintCellHeadArch st) st.memory := by
  let out := SectorLisp.X86.setReg st (fullImagePrintCellHeadReg) (fullImagePrintCellHeadValue st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImagePrintCellHeadEA) : Operand .word))
      (fullImagePrintCellHeadValue st) st.memory (fullImagePrintCellHeadBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImagePrintCellHeadAddress st))
  simpa only [List.append_nil,fullImagePrintCellHeadDecoded,fullImagePrintCellHeadArch,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg (fullImagePrintCellHeadReg)) (.operand (.mem (fullImagePrintCellHeadEA)))
      (fullImagePrintCellHeadValue st) st.memory st.memory st.memory (fullImagePrintCellHeadBeats st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister (fullImagePrintCellHeadReg) (fullImagePrintCellHeadValue st) st.memory))

theorem fullImage_print_cell_head_arch (st : ArchitecturalState) :
    fullImagePrintCellHeadArch st = SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.printListSiteInstruction fullImagePrintCellHeadSite) 2 st := by
  simp [fullImagePrintCellHeadArch,fullImagePrintCellHeadValue,fullImagePrintCellHeadAddress,
    fullImagePrintCellHeadEA,fullImagePrintCellHeadReg,fullImagePrintCellHeadSite,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.printListSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]


end SlispCompiler.Correctness
