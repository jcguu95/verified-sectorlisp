import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- One current key reaches the real scanner with live resources and scalars.
Aided by Muse Spark and Codex. -/
/-- This is the actual loop arm complementary to terminal delimiter return.
No prior successful iteration or reconstructed buffer/caller memory is assumed. -/
theorem fullCompile_getToken_keyboard_loop_boundary {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 12 ≤ reserve) (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) (high : 32768 ≤ scratch)
    (available : world.keys = key :: remaining)
    (loop : (readByteReg before .dl).toNat ≤ 32 ∨
      (41 < (readByteReg before .dl).toNat ∧ 41 < (normalizeEchoByte key.ascii).toNat)) :
    ∃ next out count requests, lookupLabel image.labels 20 = .ok next ∧
      SectorLisp.X86.BiosExecution count before out world
        {world with keys := remaining,teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 31 else 25)+
        (if (readByteReg before .dl).toNat ≤ 32 then 0 else 6) ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit reserve ∧
      FullImageKeyboardEnvironment out {world with keys := remaining,teletype := world.teletype++requests} (cursor+2) ∧
      TokenPrefixRep out scratch token ∧ out.ip = BitVec.ofNat 16 next ∧
      out.regs .di = before.regs .di ∧ out.regs .sp = before.regs .sp ∧ out.regs .si = before.regs .si ∧
      out.regs .ax = before.regs .dx ∧ out.regs .bp = key.word ∧ readByteReg out .dl = normalizeEchoByte key.ascii ∧
      loadWord out .ds 0xfffe = loadWord before .ds 0xfffe ∧
      loadWord out .ss (out.regs .sp) = loadWord before .ss (before.regs .sp) ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      FullImageKeyboardMemoryFrame before out ∧ loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
  obtain ⟨next,out,count,requests,nextFound,_,run,countEq,outPre,outQueue,outToken,di,ip,ax,bp,dl,characters,frame,sp,si⟩ :=
    fullCompile_getToken_keyboard_decision_registers compiled pre covered keyboard found entry tokenRep high available
  have boundary : out.ip = BitVec.ofNat 16 next := by
    rcases loop with space | ⟨above,new⟩
    · simpa [space] using ip
    · have notSpace : ¬(readByteReg before .dl).toNat ≤ 32 := by omega
      have notDelimiter : ¬(readByteReg before .dl).toNat ≤ 41 := by omega
      simpa [notSpace,notDelimiter,new] using ip
  have exactCount : count = (if key.ascii = BitVec.ofNat 8 13 then 31 else 25)+
      (if (readByteReg before .dl).toNat ≤ 32 then 0 else 6) := by
    rcases loop with space | ⟨above,_⟩
    · simpa [space] using countEq
    · have notSpace : ¬(readByteReg before .dl).toNat ≤ 32 := by omega
      have notDelimiter : ¬(readByteReg before .dl).toNat ≤ 41 := by omega
      simpa [notSpace,notDelimiter] using countEq
  have ds := pre.representation.runtime.evaluation.heap.ds
  have ss : before.segments .ss = 0x7c0 := (pre.stackSegment.trans pre.dataSegment.symm).trans ds
  have lower : 12 ≤ (before.regs .sp).toNat := by have bound := pre.room.lower;omega
  have word : loadWord out .ss (out.regs .sp) = loadWord before .ss (before.regs .sp) := by
    rw [sp]
    exact frame.boot_word ss lower (by have bound := pre.room.upper;omega) (Or.inr (Nat.le_refl _))
  exact ⟨next,out,count,requests,nextFound,run,exactCount,outPre,outQueue,outToken,boundary,di,sp,si,
    ax,bp,dl,frame.buffer_word pre,word,characters,frame,frame.stack_boundary_word pre⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_loop_boundary
