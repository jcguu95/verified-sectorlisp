import SlispCompiler.Correctness.FullImageGetTokenDelimiterDispatch
import SlispCompiler.Correctness.FullImageGetTokenKeyboardPostSpaceRegisters
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- One actual key and all three native decisions reach repeat or token finish.
Aided by Muse Spark and Codex. -/
/-- All three actual comparisons follow the real keyboard/echo execution.
The input is the current token/queue/resources, not successful prior traces.
The SAME endpoint reaches label20 or exact label22 and retains true DI/token,
original reserve, updated cache/queue, actual BIOS events and caller memory. -/
theorem fullCompile_getToken_keyboard_decision_registers {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) (high : 32768 ≤ scratch)
    (available : world.keys = key :: remaining) :
    ∃ next out count requests, lookupLabel image.labels 20 = .ok next ∧ lookupLabel image.labels 22 = .ok (target+40) ∧
      SectorLisp.X86.BiosExecution count before out world
        {world with keys := remaining,teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 31 else 25) +
        (if (readByteReg before .dl).toNat ≤ 32 then 0 else if (readByteReg before .dl).toNat ≤ 41 then 3 else 6) ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit reserve ∧
      FullImageKeyboardEnvironment out {world with keys := remaining,teletype := world.teletype++requests} (cursor+2) ∧
      TokenPrefixRep out scratch token ∧ out.regs .di = before.regs .di ∧
      out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next
        else if (readByteReg before .dl).toNat ≤ 41 then BitVec.ofNat 16 (target+40)
        else if 41 < (normalizeEchoByte key.ascii).toNat then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+40)) ∧
      out.regs .ax = before.regs .dx ∧ out.regs .bp = key.word ∧ readByteReg out .dl = normalizeEchoByte key.ascii ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      FullImageKeyboardMemoryFrame before out ∧ out.regs .sp = before.regs .sp ∧ out.regs .si = before.regs .si := by
  obtain ⟨actual,_,actualFound,_,finishFound,_,_,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨next,current,count,requests,nextFound,run,countEq,currentPre,currentQueue,currentToken,di,ip,ax,bp,dl,characters,frame,sp,si⟩ :=
    fullCompile_getToken_keyboard_post_space_registers compiled pre covered keyboard found entry tokenRep high available
  by_cases space : (readByteReg before .dl).toNat ≤ 32
  · refine ⟨next,current,count,requests,nextFound,finishFound,run,?_,currentPre,currentQueue,currentToken,di,?_,ax,bp,dl,characters,frame,sp,si⟩
    · simpa [space] using countEq
    · simpa [space] using ip
  · have currentIp : current.ip = BitVec.ofNat 16 (target+19) := by simpa [space] using ip
    obtain ⟨actualNext,out,tailCount,actualNextFound,_,tail,tailCountEq,outPre,outQueue,outToken,outIp,memory,segments,regs⟩ :=
      fullCompile_getToken_delimiter_dispatch compiled currentPre currentQueue found currentIp currentToken
    have nextEq : actualNext = next := by rw [nextFound] at actualNextFound;exact (Except.ok.inj actualNextFound).symm
    subst actualNext
    have al : readByteReg current .al = readByteReg before .dl := by
      simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false]
      rw [ax]
    rw [al] at tailCountEq outIp
    rw [dl] at outIp
    have finalFrame : FullImageKeyboardMemoryFrame before out := by
      refine ⟨segments.trans frame.segments,?_⟩
      intro point cursorOutside stackOutside
      rw [memory]
      exact frame.bytes point cursorOutside stackOutside
    refine ⟨next,out,count+tailCount,requests,nextFound,finishFound,?_,?_,outPre,outQueue,outToken,
      (congrFun regs .di).trans di,?_,(congrFun regs .ax).trans ax,(congrFun regs .bp).trans bp,?_,characters,finalFrame,(congrFun regs .sp).trans sp,(congrFun regs .si).trans si⟩
    · simpa using bios_execution_append run tail
    · rw [countEq,tailCountEq]
      simp [space]
    · simpa [space] using outIp
    · simpa only [readByteReg,regs] using dl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_decision_registers
