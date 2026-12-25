import SlispCompiler.Correctness.FullImageApplyLambdaCode
import SlispCompiler.Correctness.FullImageGcFreshMovData
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageApplyLambdaMovEA (parameters : Bool) : EA16 := if parameters then ⟨.di,0,.none⟩ else ⟨.bxdi,0,.none⟩
def fullImageApplyLambdaMovSite (parameters : Bool) : SectorLisp.X86.ApplyLambdaSite := if parameters then .parameters else .tail
def fullImageApplyLambdaMovAddress (parameters : Bool) (st : ArchitecturalState) : Address :=
  operandAddress st none (fullImageApplyLambdaMovEA parameters)
def fullImageApplyLambdaMovValue (parameters : Bool) (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageApplyLambdaMovAddress parameters st)
def fullImageApplyLambdaMovBeats (parameters : Bool) (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamReadBeats st.memory (fullImageApplyLambdaMovAddress parameters st)
def fullImageApplyLambdaMovArch (parameters : Bool) (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (SectorLisp.X86.setReg st .di (fullImageApplyLambdaMovValue parameters st)) 2

def fullImageApplyLambdaMovDecoded (parameters : Bool) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .di) (.operand (.mem (fullImageApplyLambdaMovEA parameters)))
  formValid := by cases parameters <;> decide,length := 2,remaining := [] }

/-- Both MOVs freeze the original source address before writing DI. -/
theorem fullImage_apply_lambda_mov_action (parameters : Bool) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageApplyLambdaMovDecoded parameters).instruction
      st st.memory (fullImageApplyLambdaMovBeats parameters st) (fullImageApplyLambdaMovArch parameters st) st.memory := by
  let out := SectorLisp.X86.setReg st .di (fullImageApplyLambdaMovValue parameters st)
  have read : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem (fullImageApplyLambdaMovEA parameters) : Operand .word))
      (fullImageApplyLambdaMovValue parameters st) st.memory (fullImageApplyLambdaMovBeats parameters st) st.memory :=
    OperandBus.Read.wordMemory _ _ _ _ _ (fullImageRam_readWord st.memory (fullImageApplyLambdaMovAddress parameters st))
  simpa only [List.append_nil,fullImageApplyLambdaMovDecoded,fullImageApplyLambdaMovArch,out] using (ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg .di) (.operand (.mem (fullImageApplyLambdaMovEA parameters)))
      (fullImageApplyLambdaMovValue parameters st) st.memory st.memory st.memory
      (fullImageApplyLambdaMovBeats parameters st) [] out trivial
      (TransferBus.SourceRead.operand _ _ _ _ _ read)
      (OperandBus.Write.wordRegister .di (fullImageApplyLambdaMovValue parameters st) st.memory)))

theorem fullImage_apply_lambda_mov_arch (parameters : Bool) (st : ArchitecturalState) :
    fullImageApplyLambdaMovArch parameters st = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.applyLambdaSiteInstruction (fullImageApplyLambdaMovSite parameters)) 2 st := by
  cases parameters <;> simp [fullImageApplyLambdaMovArch,fullImageApplyLambdaMovValue,fullImageApplyLambdaMovAddress,
    fullImageApplyLambdaMovEA,fullImageApplyLambdaMovSite,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.applyLambdaSiteInstruction,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
    SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.effectiveOffset,
    SectorLisp.X86.loadWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    operandAddress,effectiveOffset,EA16.defaultSegment]

def fullImageApplyLambdaMovConsumed (parameters : Bool) (machine : Machine) : Machine :=
  if parameters then fullImageFreshTwoConsumed machine 342 else fullImageGcPairConsumed machine 340 0x5739
def fullImageApplyLambdaMovFetchEvents (parameters : Bool) (machine : Machine) : List PrefetchBus.Event :=
  if parameters then fullImageFreshTwoEvents true machine 342 else fullImageGcPairEvents machine 340 0x8b 0x5739

/-- Original runtime338..343 supplies the actual ModRM/next opcode word. -/
theorem fullCompile_apply_lambda_mov_word {text : String} {image : Image} {machine : Machine}
    (parameters : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (if parameters then 342 else 340) = if parameters then 0x3d8b else 0x5739 := by
  have window := fullCompile_applyLambda_originalWindow compiled runtime (offset := 338) (length := 6) (by decide) (by decide)
  cases parameters
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 340) = 0x5739
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 340+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 341 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 340) = 0x39 := window 2 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 341) = 0x57 := window 3 (by decide)
    rw [low,high];rfl
  · change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 342) = 0x3d8b
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 342+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 343 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 342) = 0x8b := window 4 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 343) = 0x3d := window 5 (by decide)
    rw [low,high];rfl

def fullCompile_apply_lambda_mov_parsed {text : String} {image : Image} {machine : Machine}
    (parameters : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes = if parameters then [] else [0x8b])
    (next : machine.prefetch.nextOffset = if parameters then 342 else 340) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageApplyLambdaMovConsumed parameters machine)
      machine.arch.memory machine.arch.memory := by
  have word := fullCompile_apply_lambda_mov_word parameters compiled runtime cs
  cases parameters
  · exact {
      events := fullImageApplyLambdaMovFetchEvents false machine,bytes := [0x8b,0x39],decoded := fullImageApplyLambdaMovDecoded false
      actualParse := rfl,exhausted := rfl
      read := fullImageGc_queued_pair queue next owner
        (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }
  · have read := fullImage_fresh_two_read true machine 342 queue next owner (by
      rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
    change fullImageFreshTripleWord machine 342 = 0x3d8b at word
    rw [word] at read
    exact {
      events := fullImageApplyLambdaMovFetchEvents true machine,bytes := [0x8b,0x3d],decoded := fullImageApplyLambdaMovDecoded true
      actualParse := rfl,exhausted := rfl,read := read }

end SlispCompiler.Correctness
