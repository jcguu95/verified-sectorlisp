import SlispCompiler.Correctness.FullImageGetTokenSourceLiveFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original source READ, both initial lookahead arms to actual keyboard entry.
Aided by Muse Spark and Codex. -/
private theorem steps_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih last)

/-- Both original READ arms reach actual label21: ten steps without a token
byte, fifteen with the real initial DL stored at heap frontier. Original
resources/queue/DI/token share one endpoint; bounds are live initial scalars. -/
theorem fullCompile_getToken_source_keyboard_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (stackSafe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat)
    (bufferSafe : 32768+4*semantic.eval.data.next ≤ (loadWord machine .ds 0xfffe).toNat) :
    ∃ target next out, lookupLabel image.labels 9 = .ok target ∧
      lookupLabel image.labels 20 = .ok (target+14) ∧ lookupLabel image.labels 21 = .ok next ∧
      ArchitectureCore.Steps (if (readByteReg machine .dl).toNat ≤ 32 then 10 else 15) machine out ∧
      FullImageExecutionPre image semantic out limit (reserve-2) ∧
      FullImageKeyboardEnvironment out world cursor ∧ out.ip = BitVec.ofNat 16 next ∧
      TokenPrefixRep out (32768+4*semantic.eval.data.next)
        (if (readByteReg machine .dl).toNat ≤ 32 then [] else [readByteReg machine .dl]) ∧
      out.regs .di = BitVec.ofNat 16 (32768+4*semantic.eval.data.next+
        (if (readByteReg machine .dl).toNat ≤ 32 then 0 else 1)) := by
  obtain ⟨target,found,initial,initialPre,initialKeyboard,initialIp,di,tokenRep,label20⟩ :=
    fullCompile_getToken_source_initialization compiled pre keyboard stackSafe
  let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
  have original := pre.toFullImageCallPre.toExecutionPre
  have ds : machine.segments .ds = 0x7c0 := by rw [original.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ss : machine.segments .ss = 0x7c0 := by rw [original.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2 ≤ (machine.regs .sp).toNat := by have bound := original.room.lower;omega
  have live := fullImage_getToken_initialized_live_frame (target := target) ds ss lower original.room.upper
  have buffer : loadWord entered .ds 0xfffe = loadWord machine .ds 0xfffe := live.1
  have dl : readByteReg entered .dl = readByteReg machine .dl := live.2
  obtain ⟨next,dispatch,nextFound,run,dispatchPre,dispatchKeyboard,ip,character,diFrame,copied,memory,segments⟩ :=
    fullCompile_getToken_look_dispatch (before := entered) compiled initialPre initialKeyboard label20 initialIp tokenRep
  have prefixRun : ArchitectureCore.Steps 10 machine dispatch := steps_append initial run
  have destination : dispatch.regs .di = encodeCell semantic.eval.data.next := diFrame.trans di
  have capacity := initialPre.representation.runtime.evaluation.heap.capacity
  have destinationNat : (dispatch.regs .di).toNat = 32768+4*semantic.eval.data.next := by rw [destination,encodeCell_toNat capacity]
  have bufferFrame : loadWord dispatch .ds 0xfffe = loadWord machine .ds 0xfffe := by
    unfold loadWord
    rw [memory,segments]
    exact buffer
  have currentCharacter : readByteReg dispatch .al = readByteReg machine .dl := character.trans dl
  by_cases space : (readByteReg machine .dl).toNat ≤ 32
  · have finalIp : dispatch.ip = BitVec.ofNat 16 next := by simpa only [dl,space,ite_true] using ip
    refine ⟨target,next,dispatch,found,label20,nextFound,?_,dispatchPre,dispatchKeyboard,finalIp,?_,?_⟩
    · simpa only [space,ite_true] using prefixRun
    · simpa only [space,ite_true] using copied
    · simpa only [space,ite_true,Nat.add_zero,encodeCell] using destination
  · have currentIp : dispatch.ip = BitVec.ofNat 16 ((target+14)+12) := by simpa only [dl,space,ite_false,Nat.add_assoc] using ip
    have currentSafe : (dispatch.regs .di).toNat ≤ (loadWord dispatch .ds 0xfffe).toNat := by rw [destinationNat,bufferFrame];exact bufferSafe
    have currentDestination : dispatch.regs .di = BitVec.ofNat 16 (32768+4*semantic.eval.data.next+([] : List Byte).length) := by simpa only [List.length_nil,Nat.add_zero,encodeCell] using destination
    have currentRoom : 32768+4*semantic.eval.data.next+([] : List Byte).length+1 < 65536 := by simp only [List.length_nil];omega
    have currentNonzero : readByteReg dispatch .al ≠ 0 := by
      rw [currentCharacter]
      intro equal
      have numeric : (readByteReg machine .dl).toNat = 0 := by rw [equal];rfl
      omega
    obtain ⟨store,storePre,storeKeyboard,stored,finalFound,finalIp,finalDi,_,_,_⟩ :=
      fullCompile_getToken_buffer_store (before := dispatch) compiled dispatchPre dispatchKeyboard label20 currentIp currentSafe
        copied currentDestination currentRoom currentNonzero (by rw [destinationNat];exact Nat.le_refl _)
    let out := nativeGetTokenExchange (getTokenStore (nativeGetTokenBufferStoreReady dispatch))
    have nextEq : next = (target+14)+26 := by rw [finalFound] at nextFound;exact (Except.ok.inj nextFound).symm
    refine ⟨target,next,out,found,label20,nextFound,?_,storePre,storeKeyboard,?_,?_,?_⟩
    · simpa only [space,ite_false] using steps_append prefixRun store
    · simpa only [nextEq] using finalIp
    · simpa only [space,ite_false,List.nil_append,currentCharacter] using stored
    · rw [destination] at finalDi
      simpa only [space,ite_false,encodeCell] using finalDi.trans (BitVec.ofNat_add_ofNat (32768+4*semantic.eval.data.next) 1)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_keyboard_entry
