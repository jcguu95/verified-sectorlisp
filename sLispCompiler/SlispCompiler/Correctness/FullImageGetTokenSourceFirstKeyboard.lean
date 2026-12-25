import SlispCompiler.Correctness.FullImageGetTokenSourceKeyboardEntry
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual first keyboard return from original source READ.
Aided by Muse Spark and Codex. -/
private theorem steps_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih last)

/-- Keyboard scratch/cursor writes preserve every genuine high token byte. -/
theorem FullImageKeyboardMemoryFrame.token_prefix {before out : State} {scratch : Nat} {token : List Byte}
    (frame : FullImageKeyboardMemoryFrame before out) (rep : TokenPrefixRep before scratch token)
    (ds : before.segments .ds = 0x7c0) (upper : (before.regs .sp).toNat+1 < 32768)
    (high : 32768 ≤ scratch) : TokenPrefixRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  rw [frame.segments]
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat = 31744+scratch+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show scratch+i < 65536 by have bound := rep.bound;omega)]
    omega
  exact (frame.bytes _ (Or.inl (by rw [point];have bound := rep.bound;omega))
    (Or.inr (by rw [point];omega))).trans (rep.bytes i inside)

/-- Actual source architecture prefix and actual first BIOS keyboard suffix
compose without replay. Original reserve14 pays CALL2 and scratch12. The BIOS
statement covers the suffix; complete original-prefix BIOS events remain a
separate composition duty. Token bytes, cache/resources and queue are genuine. -/
theorem fullCompile_getToken_source_first_keyboard {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word} {key : BiosKey} {remaining : List BiosKey}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 14 ≤ reserve)
    (stackSafe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat)
    (bufferSafe : 32768+4*semantic.eval.data.next ≤ (loadWord machine .ds 0xfffe).toNat)
    (available : world.keys = key :: remaining) :
    ∃ target entry out count requests, lookupLabel image.labels 21 = .ok target ∧
      ArchitectureCore.Steps (if (readByteReg machine .dl).toNat ≤ 32 then 10 else 15) machine entry ∧
      SectorLisp.X86.BiosExecution count entry out world
        {world with keys := remaining,teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 28 else 22) ∧
      ArchitectureCore.Steps ((if (readByteReg machine .dl).toNat ≤ 32 then 10 else 15)+count) machine out ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit (reserve-2) ∧
      FullImageKeyboardEnvironment out {world with keys := remaining,teletype := world.teletype++requests} (cursor+2) ∧
      TokenPrefixRep out (32768+4*semantic.eval.data.next)
        (if (readByteReg machine .dl).toNat ≤ 32 then [] else [readByteReg machine .dl]) ∧
      out.ip = BitVec.ofNat 16 (target+9) ∧ out.regs .bp = key.word ∧
      readByteReg out .dl = normalizeEchoByte key.ascii ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) := by
  obtain ⟨sourceTarget,target,entry,_,_,found,sourceRun,entryPre,entryKeyboard,ip,tokenRep,_⟩ :=
    fullCompile_getToken_source_keyboard_entry compiled pre keyboard stackSafe bufferSafe
  obtain ⟨count,out,requests,run,outPre,characters,countEq,outIp,_,outKeyboard,_,bp,dl,frame⟩ :=
    fullCompile_getToken_keyboard_queue_protected_return compiled entryPre (by omega) found ip
      entryKeyboard.code entryKeyboard.vector entryKeyboard.queue available entryKeyboard.stub
  have ds : entry.segments .ds = 0x7c0 := entryPre.representation.runtime.evaluation.heap.ds
  have tokenPost := frame.token_prefix tokenRep ds entryPre.room.upper (by omega)
  exact ⟨target,entry,out,count,requests,found,sourceRun,run,countEq,
    steps_append sourceRun (bios_execution_steps run),outPre,outKeyboard,tokenPost,outIp,bp,dl,characters⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.token_prefix
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_first_keyboard
