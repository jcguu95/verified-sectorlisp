import SlispCompiler.Correctness.FullImageGetTokenSourceGuardBios
import SlispCompiler.Correctness.FullImageGetTokenSourceLiveFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Complete original READ CALL/patch/guard/MOV BIOS prefix.
Aided by Muse Spark and Codex. -/
private theorem runtime_succ {n : Nat} {before middle out : State}
    (steps : RuntimeCore.Steps n before middle) (last : RuntimeCore.Step middle out) :
    RuntimeCore.Steps (n+1) before out := by
  induction steps generalizing out with
  | zero st => exact .succ last (.zero _)
  | succ first rest ih => exact .succ first (ih last)
private theorem init_metadata (before : State) :
    (getTokenEnter before).memory = before.memory ∧ (getTokenEnter before).segments = before.segments ∧
      (getTokenEnter before).regs .sp = before.regs .sp := ⟨rfl,rfl,rfl⟩
private theorem jump_metadata (before : State) (distance : Word) :
    (RuntimeCore.execute false (.jumpRelative distance) 3 before).memory = before.memory ∧
      (RuntimeCore.execute false (.jumpRelative distance) 3 before).segments = before.segments ∧
      (RuntimeCore.execute false (.jumpRelative distance) 3 before).regs .sp = before.regs .sp := ⟨rfl,rfl,rfl⟩
private theorem guard_init_metadata (before : State) :
    let compared := RuntimeCore.execute false nativeConsCmpInstruction 4 before
    let branched := RuntimeCore.execute false nativeConsGuardBranchInstruction 2 compared
    let skipped := RuntimeCore.execute false nativeConsGuardSkipInstruction 3 branched
    let entered := getTokenEnter skipped
    entered.memory = before.memory ∧ entered.segments = before.segments ∧ entered.regs .sp = before.regs .sp := by
  let compared := RuntimeCore.execute false nativeConsCmpInstruction 4 before
  let branched := RuntimeCore.execute false nativeConsGuardBranchInstruction 2 compared
  let skipped := RuntimeCore.execute false nativeConsGuardSkipInstruction 3 branched
  have init := init_metadata skipped
  exact ⟨init.1.trans ((nativeCons_guardSkip_memory branched).trans ((nativeCons_guardBranch_memory compared).trans
      (nativeCons_cmp_memory before))),
    init.2.1.trans ((nativeCons_guardSkip_segments branched).trans ((nativeCons_guardBranch_segments compared).trans
      (nativeCons_cmp_segments before))),
    init.2.2.trans ((congrFun (nativeCons_guardSkip_registers branched) .sp).trans
      ((congrFun (nativeCons_guardBranch_registers compared) .sp).trans
        (congrFun (nativeCons_cmp_registers before) .sp)))⟩
private theorem init_call_frame (machine : State) (target : Nat) :
    let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
    entered.memory = (getObjectTokenCall machine).memory ∧
      entered.segments = (getObjectTokenCall machine).segments ∧ entered.regs .sp = (getObjectTokenCall machine).regs .sp := by
  have guard := guard_init_metadata (fullImageGetTokenPatchedAfter machine target)
  have patch := jump_metadata (getObjectTokenCall machine) (BitVec.ofNat 16 (target+65536-(86+3)))
  refine ⟨?_,?_,?_⟩
  · exact Eq.trans (b := (fullImageGetTokenPatchedAfter machine target).memory) guard.1 patch.1
  · exact Eq.trans (b := (fullImageGetTokenPatchedAfter machine target).segments) guard.2.1 patch.2.1
  · simp only [fullImageGetTokenGuardAfterSkip,fullImageGetTokenGuardAfterBranch,fullImageGetTokenGuardAfterCmp]
    rw [guard.2.2]
    unfold fullImageGetTokenPatchedAfter
    rw [patch.2.2]

/-- Actual source raw182 CALL, patched raw86, normal guard and MOV DI,CX
form six BIOS steps. The SAME endpoint supplies real label20/heap scratch,
empty token/resources/queue/live buffer/pending DL and saved return185/SP-2. -/
theorem fullCompile_getToken_source_initialization_bios {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
      RuntimeCore.Steps 6 machine entered ∧ SectorLisp.X86.BiosExecution 6 machine entered world world [] ∧
      FullImageExecutionPre image semantic entered limit (reserve-2) ∧ FullImageKeyboardEnvironment entered world cursor ∧
      entered.ip = BitVec.ofNat 16 (target+14) ∧ entered.regs .di = encodeCell semantic.eval.data.next ∧
      TokenPrefixRep entered (32768+4*semantic.eval.data.next) [] ∧ lookupLabel image.labels 20 = .ok (target+14) ∧
      entered.regs .sp = machine.regs .sp-2 ∧ loadWord entered .ss (entered.regs .sp) = 185 ∧
      loadWord entered .ds 0xfffe = loadWord machine .ds 0xfffe ∧ readByteReg entered .dl = readByteReg machine .dl := by
  obtain ⟨target,found,initialRun,_,guardPre,_,guardIp⟩ := fullCompile_getToken_source_guard_bios compiled pre keyboard safe
  obtain ⟨actual,actualFound,_,outPre,outQueue,outIp,di,tokenRep,nextFound⟩ := fullCompile_getToken_source_initialization compiled pre keyboard safe
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨actual,actualFound,base,window,_⟩ := fullCompile_getToken_initialization_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  let skipped := fullImageGetTokenGuardAfterSkip machine target
  let entered := getTokenEnter skipped
  have relative : target+12-image.layout.codeStart = target-image.layout.codeStart+12 := by omega
  have init : RuntimeCore.Step skipped entered :=
    fullImage_literal_two_runtime_step (before := skipped) (target := target+12) (instruction := getTokenSiteInstruction .enter)
      (b0 := 0x89) (b1 := 0xcf) (by omega) (by simpa only [relative] using window)
      guardPre.nativeCode guardPre.codeSegment guardIp (by decide) (by decide) (by intro tail;rfl)
  have run : RuntimeCore.Steps 6 machine entered := runtime_succ initialRun init
  have frame := init_call_frame machine target
  have sp : entered.regs .sp = machine.regs .sp-2 := frame.2.2.trans (get_object_token_call_registers machine).1
  have word : loadWord entered .ss (entered.regs .sp) = 185 := by
    unfold loadWord;rw [frame.1,frame.2.1,frame.2.2];exact get_object_token_call_return_word pre.entry
  have original := pre.toFullImageCallPre.toExecutionPre
  have ds : machine.segments .ds = 0x7c0 := original.representation.runtime.evaluation.heap.ds
  have ss : machine.segments .ss = 0x7c0 := (original.stackSegment.trans original.dataSegment.symm).trans ds
  have live := fullImage_getToken_initialized_live_frame (target := target) ds ss (by have h := original.room.lower;omega) original.room.upper
  exact ⟨target,found,run,bios_execution_base_steps run world,outPre,outQueue,outIp,di,tokenRep,nextFound,sp,word,live.1,live.2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_initialization_bios
