import SlispCompiler.Correctness.FullImageGetTokenFinishBoundary
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- One current key reaches the real token return under its actual delimiter decision.
Aided by Muse Spark and Codex. -/
/-- Original live buffer/caller scalars derive the final guard and RET premises.
The real key/echo/three decisions/finish form one BIOS trace, retaining true
NUL token, cache/queue/resources and the original saved near-return word. -/
theorem fullCompile_getToken_keyboard_finish_boundary {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 12 ≤ reserve) (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) (high : 32768 ≤ scratch)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat)
    (upper : (before.regs .sp).toNat+3 < 32768)
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat)
    (belowBoundary : (before.regs .di).toNat<65532)
    (available : world.keys = key :: remaining)
    (terminal : 32 < (readByteReg before .dl).toNat ∧
      ((readByteReg before .dl).toNat ≤ 41 ∨ (normalizeEchoByte key.ascii).toNat ≤ 41)) :
    ∃ out count requests, SectorLisp.X86.BiosExecution count before out world
        {world with keys := remaining,teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 31 else 25)+
        (if (readByteReg before .dl).toNat ≤ 41 then 3 else 6)+6 ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit (reserve+2) ∧
      FullImageKeyboardEnvironment out {world with keys := remaining,teletype := world.teletype++requests} (cursor+2) ∧
      ScratchTokenRep out scratch token ∧ out.ip = loadWord before .ss (before.regs .sp) ∧
      out.regs .sp = before.regs .sp+2 ∧ out.regs .di = before.regs .di ∧
      out.regs .ax = before.regs .si ∧ out.regs .si = before.regs .dx ∧ out.regs .bp = key.word ∧
      readByteReg out .dl = normalizeEchoByte key.ascii ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      (∀ offset : Word, offset.toNat+1 < 32768 →
        (offset.toNat+1 < (before.regs .sp).toNat-12 ∨ (before.regs .sp).toNat ≤ offset.toNat) →
        loadWord out .ss offset = loadWord before .ss offset) ∧ loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
  obtain ⟨next,current,count,requests,nextFound,finishFound,run,countEq,currentPre,currentQueue,currentToken,di,ip,ax,bp,dl,characters,frame,sp,si⟩ :=
    fullCompile_getToken_keyboard_decision_registers compiled pre covered keyboard found entry tokenRep high available
  have notSpace : ¬(readByteReg before .dl).toNat ≤ 32 := by have low := terminal.1;omega
  have boundary : current.ip = BitVec.ofNat 16 (target+40) := by
    by_cases old : (readByteReg before .dl).toNat ≤ 41
    · simpa [notSpace,old] using ip
    · have new : (normalizeEchoByte key.ascii).toNat ≤ 41 := by rcases terminal.2 with old' | fresh;contradiction;exact fresh
      have notAbove : ¬41 < (normalizeEchoByte key.ascii).toNat := by omega
      simpa [notSpace,old,notAbove] using ip
  have buffer := frame.buffer_word pre
  have currentDestination : current.regs .di = BitVec.ofNat 16 (scratch+token.length) := di.trans destination
  have currentScratch : 32768+4*(fullImageKeyboardCachedSemantic semantic key.word).eval.data.next ≤ (current.regs .di).toNat := by
    rw [di]
    exact heapScratch
  have currentUpper : (current.regs .sp).toNat+3 < 32768 := by rw [sp];exact upper
  have currentSafe : (current.regs .di).toNat ≤ (loadWord current .ds 0xfffe).toNat := by rw [di,buffer];exact safe
  have ds := pre.representation.runtime.evaluation.heap.ds
  have ss : before.segments .ss = 0x7c0 := (pre.stackSegment.trans pre.dataSegment.symm).trans ds
  have lower : 12 ≤ (before.regs .sp).toNat := by have bound := pre.room.lower;omega
  have word : loadWord current .ss (current.regs .sp) = loadWord before .ss (before.regs .sp) := by
    rw [sp]
    exact frame.boot_word ss lower (by omega) (Or.inr (Nat.le_refl _))
  obtain ⟨out,tail,outPre,outQueue,outToken,outIp,outSp,outDi,outAx,outSi,outBp,outDl,caller,outBoundary⟩ :=
    fullCompile_getToken_finish_boundary compiled currentPre currentQueue finishFound boundary currentToken
      currentDestination currentScratch currentUpper currentSafe (by rw [di];exact belowBoundary)
  refine ⟨out,count+6,requests,by simpa using bios_execution_append run tail,?_,outPre,outQueue,outToken,
    outIp.trans word,?_,outDi.trans di,outAx.trans si,outSi.trans ax,outBp.trans bp,outDl.trans dl,characters,?_,outBoundary.trans (frame.stack_boundary_word pre)⟩
  · rw [countEq]
    simp [notSpace]
  · rw [outSp,sp]
  · intro offset bound outside
    exact (caller offset bound).trans (frame.boot_word ss lower (by omega) outside)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_finish_boundary
