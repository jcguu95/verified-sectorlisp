import SlispCompiler.Correctness.FullImageInternCmpsbPrimitive
import SlispCompiler.Correctness.FullImageFreshOpcodeRead
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual SCASB reads ES:DI and subtracts that byte from AL.
Aided by Muse Spark and Codex. -/
def fullImageInternScasBeat (st : ArchitecturalState) : BusAccess.Beat :=
  .readByte (.memory (StringData.destinationTarget st)) (st.memory (StringData.destinationTarget st))
def fullImageInternScasArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (StringData.finishIteration .scas .byte st 0 (st.memory (StringData.destinationTarget st))) 1
def fullImageInternScasDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.string .scas .byte,
  formValid:=by decide,length:=1,remaining:=[] }
theorem fullImage_intern_scas_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternScasDecoded.instruction
      st st.memory [fullImageInternScasBeat st] (fullImageInternScasArch st) st.memory := by
  have read : OperandBus.Read OperandBus.ramPlatform st (width:=.byte) (.memory (StringData.destinationTarget st))
      (st.memory (StringData.destinationTarget st)) st.memory [fullImageInternScasBeat st] st.memory :=
    OperandBus.Read.byteMemory (platform:=OperandBus.ramPlatform) _ _ _ _ (BusAccess.RamStep.readByte _ _)
  have data := StringBus.Iteration.scas (selected:=none) .byte st (st.memory (StringData.destinationTarget st))
    st.memory st.memory [fullImageInternScasBeat st] read
  have refreshed : OperandBus.refresh OperandBus.ramPlatform st st.memory=st := rfl
  rw [refreshed] at data
  exact ExecutionData.Action.stringSingle (profiles:=profiles) (length:=1) .scas .byte st _ st.memory st.memory _ data

theorem fullImage_intern_scas_arch (st : ArchitecturalState) :
    fullImageInternScasArch st=SectorLisp.X86.RuntimeCore.execute false (.base (.base .scasb)) 1 st := by
  have flags := fullImage_cmp_byte_flags (readAccumulator .byte st) (st.memory (StringData.destinationTarget st)) st.flags
  change Arithmetic.carryFlags .byte .sbb (readAccumulator .byte st) (st.memory (StringData.destinationTarget st)) {st.flags with carry:=false}=_ at flags
  unfold fullImageInternScasArch
  simp only [StringData.finishIteration]
  rw [flags]
  cases forward : st.flags.direction <;>
    simp [StringData.updateIndices,StringData.nextIndex,StringData.elementSize,readAccumulator,
      StringData.destinationTarget,ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.RuntimeCore.execute,
      SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.scasbData,
      SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      SectorLisp.X86.stringDelta,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.setFlags,forward]
  all_goals funext reg;cases reg <;> simp [BitVec.sub_eq_add_neg]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_scas_action
#print axioms SlispCompiler.Correctness.fullImage_intern_scas_arch
