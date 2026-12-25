import SlispCompiler.Correctness.FullImageAssocCode
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageAssocMovEA (tail : Bool) : EA16 := if tail then ⟨.bxsi,0,.none⟩ else ⟨.si,0,.none⟩
def fullImageAssocMovReg (tail : Bool) : Reg := if tail then .si else .di
def fullImageAssocMovSite (tail : Bool) : SectorLisp.X86.AssocSite := if tail then .tail else .head
def fullImageAssocMovCursor (tail : Bool) : Word := if tail then 378 else 376
def fullImageAssocMovWord (tail : Bool) : Word := if tail then 0x308b else 0x3c8b
def fullImageAssocMovAddress (tail : Bool) (st : ArchitecturalState) : Address := operandAddress st none (fullImageAssocMovEA tail)
def fullImageAssocMovValue (tail : Bool) (st : ArchitecturalState) : Word := SectorLisp.X86.read16 st.memory (fullImageAssocMovAddress tail st)
def fullImageAssocMovBeats (tail : Bool) (st : ArchitecturalState) := fullImageRamReadBeats st.memory (fullImageAssocMovAddress tail st)
def fullImageAssocMovArch (tail : Bool) (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st (fullImageAssocMovReg tail) (fullImageAssocMovValue tail st)) 2

def fullImageAssocMovDecoded (tail : Bool) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg (fullImageAssocMovReg tail)) (.operand (.mem (fullImageAssocMovEA tail)))
  formValid := by cases tail <;> decide,length := 2,remaining := [] }

theorem fullImage_assoc_mov_action (tail : Bool) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageAssocMovDecoded tail).instruction st st.memory
      (fullImageAssocMovBeats tail st) (fullImageAssocMovArch tail st) st.memory := by
  let out := SectorLisp.X86.setReg st (fullImageAssocMovReg tail) (fullImageAssocMovValue tail st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImageAssocMovEA tail) : Operand .word))
      (fullImageAssocMovValue tail st) st.memory (fullImageAssocMovBeats tail st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageAssocMovAddress tail st))
  simpa only [List.append_nil,fullImageAssocMovDecoded,fullImageAssocMovArch,out] using ExecutionData.Action.transfer
    (profiles := profiles) (length := 2) _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg (fullImageAssocMovReg tail)) (.operand (.mem (fullImageAssocMovEA tail)))
      (fullImageAssocMovValue tail st) st.memory st.memory st.memory (fullImageAssocMovBeats tail st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister (fullImageAssocMovReg tail) (fullImageAssocMovValue tail st) st.memory))

theorem fullImage_assoc_mov_arch (tail : Bool) (st : ArchitecturalState) :
    fullImageAssocMovArch tail st = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.assocSiteInstruction (fullImageAssocMovSite tail)) 2 st := by
  cases tail <;> simp [fullImageAssocMovArch,fullImageAssocMovValue,fullImageAssocMovAddress,
    fullImageAssocMovEA,fullImageAssocMovReg,fullImageAssocMovSite,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.assocSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
    SectorLisp.X86.effectiveOffset,SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]

/-- Both actual aligned instruction words are preserved by full compiler patches. -/
theorem fullCompile_assoc_mov_word {text : String} {image : Image} {machine : Machine}
    (tail : Bool) (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (fullImageAssocMovCursor tail)=fullImageAssocMovWord tail := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=376) (length:=4) (by decide) (by decide)
  cases tail
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 376)=0x3c8b
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 376+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 377 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 376)=0x8b := window 0 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 377)=0x3c := window 1 (by decide)
    rw [low,high];rfl
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 378)=0x308b
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 378+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 379 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 378)=0x8b := window 2 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 379)=0x30 := window 3 (by decide)
    rw [low,high];rfl

def fullImageAssocMovConsumed (tail : Bool) (machine : Machine) := fullImageFreshTwoConsumed machine (fullImageAssocMovCursor tail)
def fullImageAssocMovFetchEvents (tail : Bool) (machine : Machine) := fullImageFreshTwoEvents true machine (fullImageAssocMovCursor tail)

def fullCompile_assoc_mov_parsed {text : String} {image : Image} {machine : Machine}
    (tail : Bool) (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=fullImageAssocMovCursor tail)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageAssocMovConsumed tail machine) machine.arch.memory machine.arch.memory := by
  have read := fullImage_fresh_two_read true machine (fullImageAssocMovCursor tail) queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];cases tail <;> decide)
  rw [fullCompile_assoc_mov_word tail compiled runtime cs] at read
  cases tail
  · exact {
      events := fullImageAssocMovFetchEvents false machine
      bytes := [0x8b,0x3c]
      decoded := fullImageAssocMovDecoded false
      actualParse := rfl
      exhausted := rfl
      read := read }
  · exact {
      events := fullImageAssocMovFetchEvents true machine
      bytes := [0x8b,0x30]
      decoded := fullImageAssocMovDecoded true
      actualParse := rfl
      exhausted := rfl
      read := read }

end SlispCompiler.Correctness
