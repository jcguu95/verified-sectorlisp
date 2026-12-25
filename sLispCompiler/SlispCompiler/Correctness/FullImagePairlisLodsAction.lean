import SlispCompiler.Correctness.FullImagePairlisCode
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshOpcodeRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisLodsAddress (st : ArchitecturalState) : Address := StringData.sourceTarget st none
def fullImagePairlisLodsValue (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImagePairlisLodsAddress st)
def fullImagePairlisLodsBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImagePairlisLodsAddress st)
def fullImagePairlisLodsArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (StringData.finishIteration .lods .word st (fullImagePairlisLodsValue st) 0) 1

def fullImagePairlisLodsDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .string .lods .word
  formValid := by decide,length := 1,remaining := [] }

/-- The actual original DS:SI word is read before AX/SI updates. -/
theorem fullImage_pairlis_lods_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 (.string .lods .word)
      st st.memory (fullImagePairlisLodsBeats st) (fullImagePairlisLodsArch st) st.memory := by
  have read : OperandBus.Read (width := .word) OperandBus.ramPlatform st
      (.memory (StringData.sourceTarget st none)) (fullImagePairlisLodsValue st)
      st.memory (fullImagePairlisLodsBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImagePairlisLodsAddress st))
  have data := StringBus.Iteration.lods (selected := none) .word st (fullImagePairlisLodsValue st)
    st.memory st.memory (fullImagePairlisLodsBeats st) read
  have refreshed : OperandBus.refresh OperandBus.ramPlatform st st.memory = st := by cases st; rfl
  rw [refreshed] at data
  exact ExecutionData.Action.stringSingle
    (profiles := profiles) (length := 1) .lods .word st _ st.memory st.memory (fullImagePairlisLodsBeats st) data

/-- The typed string action and the original Core LODSW share the same state. -/
theorem fullImage_pairlis_lods_arch (st : ArchitecturalState) :
    fullImagePairlisLodsArch st = SectorLisp.X86.pairlisArgument st := by
  cases forward : st.flags.direction <;>
    simp [fullImagePairlisLodsArch,fullImagePairlisLodsValue,fullImagePairlisLodsAddress,
      StringData.finishIteration,StringData.updateIndices,StringData.nextIndex,StringData.elementSize,
      StringData.sourceTarget,writeAccumulator,ExecutionData.advance,ControlFlow.nextIP,
      SectorLisp.X86.pairlisArgument,SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,
      SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.lodswData,
      SectorLisp.X86.loadWord,SectorLisp.X86.stringDelta,SectorLisp.X86.setReg,SectorLisp.X86.setIp,forward]
  all_goals funext r; cases r <;> simp [BitVec.sub_eq_add_neg]

end SlispCompiler.Correctness
