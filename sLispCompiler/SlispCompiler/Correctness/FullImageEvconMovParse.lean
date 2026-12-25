import SlispCompiler.Correctness.FullImageEvconPreludeCode
import SlispCompiler.Correctness.FullImageEvCadrMovParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvconMovEA : EA16 := ⟨.di,0,.none⟩
def fullImageEvconMovReg : Reg := .si
def fullImageEvconMovAddress (st : ArchitecturalState) : Address := operandAddress st none fullImageEvconMovEA
def fullImageEvconMovValue (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImageEvconMovAddress st)
def fullImageEvconMovBeats (st : ArchitecturalState) := fullImageRamReadBeats st.memory (fullImageEvconMovAddress st)
def fullImageEvconMovArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st .si (fullImageEvconMovValue st)) 2
def fullImageEvconMovDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .si) (.operand (.mem fullImageEvconMovEA))
  formValid := by decide
  length := 2,remaining := [] }

theorem fullImage_evcon_mov_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageEvconMovDecoded).instruction st st.memory
      (fullImageEvconMovBeats st) (fullImageEvconMovArch st) st.memory := by
  let out := SectorLisp.X86.setReg st (fullImageEvconMovReg) (fullImageEvconMovValue st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImageEvconMovEA) : Operand .word))
      (fullImageEvconMovValue st) st.memory (fullImageEvconMovBeats st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageEvconMovAddress st))
  simpa only [List.append_nil,fullImageEvconMovDecoded,fullImageEvconMovArch,fullImageEvconMovReg,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg (fullImageEvconMovReg)) (.operand (.mem (fullImageEvconMovEA)))
      (fullImageEvconMovValue st) st.memory st.memory st.memory (fullImageEvconMovBeats st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister (fullImageEvconMovReg) (fullImageEvconMovValue st) st.memory))

/-- MOV391 consumes the actual retained8B and aligned35/AD refill. -/
def fullCompile_evcon_mov_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0x8b]) (next : machine.prefetch.nextOffset=392) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 392 0xad35) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evconPrelude_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 392)=0x35 := window 2 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 393)=0xad := window 3 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 392)=0xad35 := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 392+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 393 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact {
    events := fullImageGcPairEvents machine 392 0x8b 0xad35
    bytes := [0x8b,0x35]
    decoded := fullImageEvconMovDecoded
    actualParse := rfl
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }

end SlispCompiler.Correctness
