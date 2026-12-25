import SlispCompiler.Correctness.FullImageEvCadrCode
import SlispCompiler.Correctness.FullPatchedRuntime
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvCadrMovEA (body : Bool) : EA16 := if body then ⟨.di,0,.none⟩ else ⟨.bxdi,0,.none⟩
def fullImageEvCadrMovReg (body : Bool) : Reg := if body then .ax else .di
def fullImageEvCadrMovSite (body : Bool) : SectorLisp.X86.EvCadrSite := if body then .body else .tail
def fullImageEvCadrMovCursor (body : Bool) : Word := if body then 408 else 406
def fullImageEvCadrMovWord (body : Bool) : Word := if body then 0xe905 else 0x8b39
def fullImageEvCadrMovAddress (body : Bool) (st : ArchitecturalState) : Address := operandAddress st none (fullImageEvCadrMovEA body)
def fullImageEvCadrMovValue (body : Bool) (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImageEvCadrMovAddress body st)
def fullImageEvCadrMovBeats (body : Bool) (st : ArchitecturalState) := fullImageRamReadBeats st.memory (fullImageEvCadrMovAddress body st)
def fullImageEvCadrMovArch (body : Bool) (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st (fullImageEvCadrMovReg body) (fullImageEvCadrMovValue body st)) 2

def fullImageEvCadrMovDecoded (body : Bool) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg (fullImageEvCadrMovReg body)) (.operand (.mem (fullImageEvCadrMovEA body)))
  formValid := by cases body <;> decide,length := 2,remaining := [] }

theorem fullImage_evcadr_mov_action (body : Bool) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageEvCadrMovDecoded body).instruction st st.memory
      (fullImageEvCadrMovBeats body st) (fullImageEvCadrMovArch body st) st.memory := by
  let out := SectorLisp.X86.setReg st (fullImageEvCadrMovReg body) (fullImageEvCadrMovValue body st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImageEvCadrMovEA body) : Operand .word))
      (fullImageEvCadrMovValue body st) st.memory (fullImageEvCadrMovBeats body st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageEvCadrMovAddress body st))
  simpa only [List.append_nil,fullImageEvCadrMovDecoded,fullImageEvCadrMovArch,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg (fullImageEvCadrMovReg body)) (.operand (.mem (fullImageEvCadrMovEA body)))
      (fullImageEvCadrMovValue body st) st.memory st.memory st.memory (fullImageEvCadrMovBeats body st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister (fullImageEvCadrMovReg body) (fullImageEvCadrMovValue body st) st.memory))

theorem fullImage_evcadr_mov_arch (body : Bool) (st : ArchitecturalState) :
    fullImageEvCadrMovArch body st = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.evCadrSiteInstruction (fullImageEvCadrMovSite body)) 2 st := by
  cases body <;> simp [fullImageEvCadrMovArch,fullImageEvCadrMovValue,fullImageEvCadrMovAddress,
    fullImageEvCadrMovEA,fullImageEvCadrMovReg,fullImageEvCadrMovSite,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.evCadrSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]

/-- The408 aligned refill retains the compiler-patched409E9 byte. -/
theorem fullCompile_evcadr_mov_word {text : String} {image : Image} {machine : Machine}
    (body : Bool) (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (fullImageEvCadrMovCursor body)=fullImageEvCadrMovWord body := by
  have window := fullCompile_evcadr_originalWindow compiled runtime (offset := 404) (length := 5) (by decide) (by decide)
  have b406 : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 406)=0x39 := window 2 (by decide)
  have b407 : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 407)=0x8b := window 3 (by decide)
  have b408 : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 408)=0x05 := window 4 (by decide)
  have member := runtimeCode_evalPatch_member (fullCompile_runtimeBuiltShape compiled) (fullCompile_label4 compiled) (index := 0) (by decide)
  have b409 : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 409)=0xe9 :=
    runtime 409 0xe9 member
  cases body
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 406)=0x8b39
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 406+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 407 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,b406,b407];rfl
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 408)=0xe905
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 408+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 409 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,b408,b409];rfl

def fullImageEvCadrMovConsumed (body : Bool) (machine : Machine) := fullImageGcPairConsumed machine (fullImageEvCadrMovCursor body) (fullImageEvCadrMovWord body)
def fullImageEvCadrMovFetchEvents (body : Bool) (machine : Machine) := fullImageGcPairEvents machine (fullImageEvCadrMovCursor body) 0x8b (fullImageEvCadrMovWord body)

def fullCompile_evcadr_mov_parsed {text : String} {image : Image} {machine : Machine}
    (body : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes = [0x8b]) (next : machine.prefetch.nextOffset = fullImageEvCadrMovCursor body)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvCadrMovConsumed body machine) machine.arch.memory machine.arch.memory := by
  have read := fullImageGc_queued_pair queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];cases body <;> decide)
    (fullCompile_evcadr_mov_word body compiled runtime cs)
  cases body
  · exact {events := fullImageEvCadrMovFetchEvents false machine,bytes := [0x8b,0x39],decoded := fullImageEvCadrMovDecoded false,actualParse := rfl,exhausted := rfl,read := read}
  · exact {events := fullImageEvCadrMovFetchEvents true machine,bytes := [0x8b,0x05],decoded := fullImageEvCadrMovDecoded true,actualParse := rfl,exhausted := rfl,read := read}

end SlispCompiler.Correctness
