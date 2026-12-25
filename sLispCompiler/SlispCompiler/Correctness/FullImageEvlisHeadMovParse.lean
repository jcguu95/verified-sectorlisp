import SlispCompiler.Correctness.FullImageEvlisDispatch223
import SlispCompiler.Correctness.FullImageEvCadrMovParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvlisHeadMovEA : EA16 := ⟨.di,0,.none⟩
def fullImageEvlisHeadMovReg : Reg := .ax
def fullImageEvlisHeadMovAddress (st : ArchitecturalState) : Address := operandAddress st none fullImageEvlisHeadMovEA
def fullImageEvlisHeadMovValue (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImageEvlisHeadMovAddress st)
def fullImageEvlisHeadMovBeats (st : ArchitecturalState) := fullImageRamReadBeats st.memory (fullImageEvlisHeadMovAddress st)
def fullImageEvlisHeadMovArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st .ax (fullImageEvlisHeadMovValue st)) 2
def fullImageEvlisHeadMovDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .ax) (.operand (.mem fullImageEvlisHeadMovEA))
  formValid := by decide
  length := 2,remaining := [] }

theorem fullImage_evlis_head_mov_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageEvlisHeadMovDecoded).instruction st st.memory
      (fullImageEvlisHeadMovBeats st) (fullImageEvlisHeadMovArch st) st.memory := by
  let out := SectorLisp.X86.setReg st (fullImageEvlisHeadMovReg) (fullImageEvlisHeadMovValue st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImageEvlisHeadMovEA) : Operand .word))
      (fullImageEvlisHeadMovValue st) st.memory (fullImageEvlisHeadMovBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageEvlisHeadMovAddress st))
  simpa only [List.append_nil,fullImageEvlisHeadMovDecoded,fullImageEvlisHeadMovArch,fullImageEvlisHeadMovReg,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg (fullImageEvlisHeadMovReg)) (.operand (.mem (fullImageEvlisHeadMovEA)))
      (fullImageEvlisHeadMovValue st) st.memory st.memory st.memory (fullImageEvlisHeadMovBeats st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister (fullImageEvlisHeadMovReg) (fullImageEvlisHeadMovValue st) st.memory))

/-- MOV229 consumes the actual retained8B and aligned05/E8 refill. -/
def fullCompile_evlis_head_mov_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0x8b]) (next : machine.prefetch.nextOffset=230) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 230 0xe805) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evlisPrelude_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 230)=0x05 := window 3 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 231)=0xe8 := window 4 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 230)=0xe805 := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 230+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 231 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact {
    events := fullImageGcPairEvents machine 230 0x8b 0xe805
    bytes := [0x8b,0x05]
    decoded := fullImageEvlisHeadMovDecoded
    actualParse := rfl
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }

end SlispCompiler.Correctness
