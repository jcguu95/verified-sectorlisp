import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageGcRamEpoch
import SlispCompiler.Correctness.FullImageFreshByteRead
import SectorLisp.Intel8086.StringBus

/- Actual LODSB reads the frozen DS:SI byte before changing SI/AL.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageLodsbAddress (st : ArchitecturalState) : Address := StringData.sourceTarget st none

def fullImageLodsbValue (st : ArchitecturalState) : Byte := st.memory (fullImageLodsbAddress st)

def fullImageLodsbBeat (st : ArchitecturalState) : BusAccess.Beat := .readByte (.memory (fullImageLodsbAddress st)) (fullImageLodsbValue st)

def fullImageLodsbArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.lodsbData st) 1

def fullImageLodsbDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.string .lods .byte,
  formValid:=by decide,length:=1,remaining:=[] }

theorem fullImage_lodsb_finish (st : ArchitecturalState) (forward : st.flags.direction=false) :
    StringData.finishIteration .lods .byte st (fullImageLodsbValue st) 0=SectorLisp.X86.lodsbData st := by
  cases st with
  | mk regs segments ip flags memory =>
    change flags.direction=false at forward
    simp only [StringData.finishIteration,StringData.updateIndices,StringData.nextIndex,StringData.elementSize,
      writeAccumulator,fullImageLodsbValue,fullImageLodsbAddress,StringData.sourceTarget,
      SectorLisp.X86.lodsbData,SectorLisp.X86.stringDelta,SectorLisp.X86.writeByteReg,
      SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,SectorLisp.X86.setReg,forward,Bool.false_eq_true,ite_false]
    congr 1
    funext reg
    cases reg <;> simp

theorem fullImage_lodsb_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) (forward : st.flags.direction=false) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageLodsbDecoded.instruction st st.memory
      [fullImageLodsbBeat st] (fullImageLodsbArch st) st.memory := by
  have read : OperandBus.Read OperandBus.ramPlatform st (width := .byte) (.memory (fullImageLodsbAddress st))
      (fullImageLodsbValue st : Value .byte) st.memory [fullImageLodsbBeat st] st.memory :=
    OperandBus.Read.byteMemory (platform := OperandBus.ramPlatform) _ _ _ _ (BusAccess.RamStep.readByte _ _)
  have body := StringBus.Iteration.lods .byte st (fullImageLodsbValue st) st.memory st.memory [fullImageLodsbBeat st] read
  have refreshed : OperandBus.refresh OperandBus.ramPlatform st st.memory=st := rfl
  rw [refreshed,fullImage_lodsb_finish st forward] at body
  exact ExecutionData.Action.stringSingle .lods .byte st (SectorLisp.X86.lodsbData st) st.memory st.memory _ body

theorem fullImage_lodsb_arch (st : ArchitecturalState) :
    fullImageLodsbArch st=SectorLisp.X86.RuntimeCore.execute false (.base (.base .lodsb)) 1 st := rfl

end SlispCompiler.Correctness
