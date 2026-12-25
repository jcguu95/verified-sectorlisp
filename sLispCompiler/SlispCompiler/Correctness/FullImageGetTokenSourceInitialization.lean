import SlispCompiler.Correctness.FullImageGetTokenInitializationBytes
import SectorLisp.X86.GetTokenEntryPrelude
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual native scanner initialization after the live five-step source guard.
Aided by Muse Spark and Codex. -/
private theorem init_loaded {image : Image} {before : State} {target : Nat}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart+12)).take 2 = [0x89,0xcf].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before) :
    ∀ i byte, ([0x89,0xcf].map (BitVec.ofNat 8))[i]? = some byte →
      before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (target+12+i))) = byte := by
  intro i byte selected
  have bound : i < 2 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
  have same := congrArg (fun bytes : List Byte => bytes[i]?) window
  simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
  have memory := code (target-image.layout.codeStart+12+i) byte same
  have address : image.layout.codeStart+(target-image.layout.codeStart+12+i)=target+12+i := by omega
  simpa only [address] using memory

/-- Exact native compiler bytes decode the real MOV DI,CX at label9+12. -/
theorem fullImage_getToken_native_initialization_step {text : String} {image : Image}
    {before : State} {target : Nat} (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image before) (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+12)) :
    ArchitectureCore.Step before (getTokenEnter before) := by
  obtain ⟨actual,actualFound,base,window,_⟩ := fullCompile_getToken_initialization_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have loaded := init_loaded base window code
  have b0 := loaded 0 (BitVec.ofNat 8 0x89) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0xcf) (by rfl)
  have fetched : (fetch before).take 2 = [0x89,0xcf] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 2 = [0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 (target+12) : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+12+0) from BitVec.ofNat_add_ofNat (target+12) 0,
      show (BitVec.ofNat 16 (target+12) : Word)+BitVec.ofNat 16 1 = BitVec.ofNat 16 (target+12+1) from BitVec.ofNat_add_ofNat (target+12) 1]
    rw [b0,b1]
    rfl
  have decoded : ArchitectureCore.decode ([0x89,0xcf]++(fetch before).drop 2) =
      some (.base (getTokenSiteInstruction .enter),2) := by rfl
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (getTokenSiteInstruction .enter),2,decoded,.base false _ 2 before⟩

private theorem init_frame (machine : State) :
    (getTokenEnter machine).memory = machine.memory ∧ (getTokenEnter machine).segments = machine.segments ∧
    (getTokenEnter machine).flags = machine.flags ∧ (getTokenEnter machine).regs .di = machine.regs .cx ∧
    (∀ reg, reg ≠ .di → (getTokenEnter machine).regs reg = machine.regs reg) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro reg apart
  change (if reg = .di then machine.regs .cx else machine.regs reg) = machine.regs reg
  exact ite_eq_right apart

/-- DI scratch initialization preserves all represented original resources. -/
theorem FullImageExecutionPre.native_token_initialize {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (getTokenEnter before) limit reserve := by
  have frame := init_frame before
  exact pre.scratch_readonly (out := getTokenEnter before) compiled frame.1 frame.2.1
    (frame.2.2.2.2 .cx (by decide)) (frame.2.2.2.2 .bp (by decide))
    (frame.2.2.2.2 .sp (by decide)) (frame.2.2.2.2 .bx (by decide)) (congrArg Flags.direction frame.2.2.1)

private theorem steps_succ {n : Nat} {before middle out : State}
    (steps : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Step middle out) :
    ArchitectureCore.Steps (n+1) before out := by
  induction steps generalizing out with
  | zero st => exact .succ last (.zero _)
  | succ first rest ih => exact .succ first (ih last)

/-- Original source entry reaches actual native scanner label20 with heap-
derived DI and empty token RAM representation at the SAME six-step endpoint.
Only CALL2 is charged; queue/resources remain actual, not restored snapshots. -/
theorem fullCompile_getToken_source_initialization {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 6 machine (getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)) ∧
      FullImageExecutionPre image semantic (getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)) world cursor ∧
      (getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)).ip = BitVec.ofNat 16 (target+14) ∧
      (getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)).regs .di = encodeCell semantic.eval.data.next ∧
      TokenPrefixRep (getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)) (32768+4*semantic.eval.data.next) [] ∧
      lookupLabel image.labels 20 = .ok (target+14) := by
  obtain ⟨target,found,previous,guardPre,guardKeyboard,ip,_,_⟩ := fullCompile_getToken_source_guard_resources compiled pre keyboard safe
  let middle := fullImageGetTokenGuardAfterSkip machine target
  have step := fullImage_getToken_native_initialization_step (before := middle) compiled guardPre.nativeCode guardPre.codeSegment found ip
  have initialized := guardPre.native_token_initialize compiled
  have frame := init_frame middle
  have ready := guardKeyboard.memory_frame (out := getTokenEnter middle) frame.1
  have finalIp : (getTokenEnter middle).ip = BitVec.ofNat 16 (target+14) := by
    change middle.ip+2 = _
    rw [ip]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2
  have destination : (getTokenEnter middle).regs .di = encodeCell semantic.eval.data.next :=
    frame.2.2.2.1.trans guardPre.representation.runtime.evaluation.heap.frontier
  have capacity := guardPre.representation.runtime.evaluation.heap.capacity
  have empty : TokenPrefixRep (getTokenEnter middle) (32768+4*semantic.eval.data.next) [] := by
    refine ⟨by simp only [List.length_nil];omega, ?_, ?_⟩
    · intro byte member;cases member
    · intro index bound;simp at bound
  obtain ⟨actual,actualFound,_,_,nextFound⟩ := fullCompile_getToken_initialization_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  exact ⟨target,found,steps_succ previous step,initialized,ready,finalIp,destination,empty,nextFound⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_native_initialization_step
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.native_token_initialize
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_initialization
