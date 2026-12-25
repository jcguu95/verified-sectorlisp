import SlispCompiler.Correctness.FullImagePairlisCode
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisMovEA (arguments : Bool) : EA16 := if arguments then ⟨.si,0,.none⟩ else ⟨.di,0,.none⟩
def fullImagePairlisMovReg (arguments : Bool) : Reg := if arguments then .si else .di
def fullImagePairlisMovSite (arguments : Bool) : SectorLisp.X86.PairlisSite := if arguments then .argumentTail else .parameter
def fullImagePairlisMovCursor (arguments : Bool) : Word := if arguments then 354 else 352
def fullImagePairlisMovWord (arguments : Bool) : Word := if arguments then 0xe834 else 0x8b3d
def fullImagePairlisMovAddress (arguments : Bool) (st : ArchitecturalState) : Address := operandAddress st none (fullImagePairlisMovEA arguments)
def fullImagePairlisMovValue (arguments : Bool) (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImagePairlisMovAddress arguments st)
def fullImagePairlisMovBeats (arguments : Bool) (st : ArchitecturalState) := fullImageRamReadBeats st.memory (fullImagePairlisMovAddress arguments st)
def fullImagePairlisMovArch (arguments : Bool) (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st (fullImagePairlisMovReg arguments) (fullImagePairlisMovValue arguments st)) 2

def fullImagePairlisMovDecoded (arguments : Bool) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg (fullImagePairlisMovReg arguments)) (.operand (.mem (fullImagePairlisMovEA arguments)))
  formValid := by cases arguments <;> decide,length := 2,remaining := [] }

theorem fullImage_pairlis_mov_action (arguments : Bool) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImagePairlisMovDecoded arguments).instruction st st.memory
      (fullImagePairlisMovBeats arguments st) (fullImagePairlisMovArch arguments st) st.memory := by
  let out := SectorLisp.X86.setReg st (fullImagePairlisMovReg arguments) (fullImagePairlisMovValue arguments st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImagePairlisMovEA arguments) : Operand .word))
      (fullImagePairlisMovValue arguments st) st.memory (fullImagePairlisMovBeats arguments st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImagePairlisMovAddress arguments st))
  simpa only [List.append_nil,fullImagePairlisMovDecoded,fullImagePairlisMovArch,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg (fullImagePairlisMovReg arguments)) (.operand (.mem (fullImagePairlisMovEA arguments)))
      (fullImagePairlisMovValue arguments st) st.memory st.memory st.memory (fullImagePairlisMovBeats arguments st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister (fullImagePairlisMovReg arguments) (fullImagePairlisMovValue arguments st) st.memory))

theorem fullImage_pairlis_mov_arch (arguments : Bool) (st : ArchitecturalState) :
    fullImagePairlisMovArch arguments st = SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.pairlisSiteInstruction (fullImagePairlisMovSite arguments)) 2 st := by
  cases arguments <;> simp [fullImagePairlisMovArch,fullImagePairlisMovValue,fullImagePairlisMovAddress,
    fullImagePairlisMovEA,fullImagePairlisMovReg,fullImagePairlisMovSite,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]

theorem fullCompile_pairlis_mov_word {text : String} {image : Image} {machine : Machine}
    (arguments : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (fullImagePairlisMovCursor arguments) = fullImagePairlisMovWord arguments := by
  have window := fullCompile_pairlis_originalWindow compiled runtime (offset := 352) (length := 4) (by decide) (by decide)
  cases arguments
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 352) = 0x8b3d
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 352+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 353 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 352) = 0x3d := window 0 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 353) = 0x8b := window 1 (by decide)
    rw [low,high];rfl
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 354) = 0xe834
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 354+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 355 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 354) = 0x34 := window 2 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 355) = 0xe8 := window 3 (by decide)
    rw [low,high];rfl

def fullImagePairlisMovConsumed (arguments : Bool) (machine : Machine) := fullImageGcPairConsumed machine (fullImagePairlisMovCursor arguments) (fullImagePairlisMovWord arguments)
def fullImagePairlisMovFetchEvents (arguments : Bool) (machine : Machine) := fullImageGcPairEvents machine (fullImagePairlisMovCursor arguments) 0x8b (fullImagePairlisMovWord arguments)

def fullCompile_pairlis_mov_parsed {text : String} {image : Image} {machine : Machine}
    (arguments : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes = [0x8b]) (next : machine.prefetch.nextOffset = fullImagePairlisMovCursor arguments)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImagePairlisMovConsumed arguments machine) machine.arch.memory machine.arch.memory := by
  have read := fullImageGc_queued_pair queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];cases arguments <;> decide)
    (fullCompile_pairlis_mov_word arguments compiled runtime cs)
  cases arguments
  · exact {events := fullImagePairlisMovFetchEvents false machine,bytes := [0x8b,0x3d],decoded := fullImagePairlisMovDecoded false,actualParse := rfl,exhausted := rfl,read := read}
  · exact {events := fullImagePairlisMovFetchEvents true machine,bytes := [0x8b,0x34],decoded := fullImagePairlisMovDecoded true,actualParse := rfl,exhausted := rfl,read := read}

end SlispCompiler.Correctness
