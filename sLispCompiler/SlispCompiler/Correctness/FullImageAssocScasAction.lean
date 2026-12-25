import SlispCompiler.Correctness.FullImageAssocCode
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageAssocScasAddress (st : ArchitecturalState) : Address := StringData.destinationTarget st
def fullImageAssocScasValue (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageAssocScasAddress st)
def fullImageAssocScasBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImageAssocScasAddress st)
def fullImageAssocScasArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (StringData.finishIteration .scas .word st 0 (fullImageAssocScasValue st)) 1

def fullImageAssocScasDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .string .scas .word
  formValid := by decide,length := 1,remaining := [] }

/-- The actual original ES:DI word is read before flags/DI updates. -/
theorem fullImage_assoc_scas_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 (.string .scas .word)
      st st.memory (fullImageAssocScasBeats st) (fullImageAssocScasArch st) st.memory := by
  have read : OperandBus.Read (width := .word) OperandBus.ramPlatform st
      (.memory (StringData.destinationTarget st)) (fullImageAssocScasValue st)
      st.memory (fullImageAssocScasBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageAssocScasAddress st))
  have data := StringBus.Iteration.scas (selected := none) .word st (fullImageAssocScasValue st)
    st.memory st.memory (fullImageAssocScasBeats st) read
  have refreshed : OperandBus.refresh OperandBus.ramPlatform st st.memory = st := by cases st; rfl
  rw [refreshed] at data
  exact ExecutionData.Action.stringSingle
    (profiles := profiles) (length := 1) .scas .word st _ st.memory st.memory (fullImageAssocScasBeats st) data

/-- SCASW typed subtraction flags match the original Core, including AF. -/
theorem fullImage_assoc_scas_flags (left right : Word) (old : Flags) :
    Arithmetic.carryFlags .word .sbb left right {old with carry:=false}=SectorLisp.X86.aluFlags .cmp left right old :=
  fullImageGc_guard_cmp_flags left right old

/-- Typed ES read/string action and original SCASW380 share one exact state. -/
theorem fullImage_assoc_scas_arch (st : ArchitecturalState) :
    fullImageAssocScasArch st=SectorLisp.X86.FullCore.execute .scasw 1 st := by
  unfold fullImageAssocScasArch
  simp only [StringData.finishIteration,readAccumulator]
  rw [fullImage_assoc_scas_flags]
  cases forward : st.flags.direction <;>
    simp [StringData.updateIndices,StringData.nextIndex,StringData.elementSize,readAccumulator,
      fullImageAssocScasValue,fullImageAssocScasAddress,StringData.destinationTarget,
      ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.FullCore.execute,SectorLisp.X86.scaswData,
      SectorLisp.X86.loadWord,SectorLisp.X86.stringDelta,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.setFlags,forward]
  all_goals funext reg;cases reg <;> simp [BitVec.sub_eq_add_neg]

end SlispCompiler.Correctness
