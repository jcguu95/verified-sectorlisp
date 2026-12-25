import SlispCompiler.Correctness.FullImageGetTokenPostSpaceDispatch
import SlispCompiler.Correctness.FullImageGetTokenKeyboardRegisterReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- One actual key and post-space branch support current-memory continuation.
Aided by Muse Spark and Codex. -/
/-- The actual current label21 keyboard/echo and post-space dispatch share a
single BIOS endpoint. Every key, including CR/LF echo, preserves true token
bytes/DI, original resources and caller memory, updates cache/private queue,
and reaches relocated label20 or the next delimiter comparison. -/
theorem fullCompile_getToken_keyboard_post_space_registers {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) (high : 32768 ≤ scratch)
    (available : world.keys = key :: remaining) :
    ∃ next out count requests, lookupLabel image.labels 20 = .ok next ∧
      SectorLisp.X86.BiosExecution count before out world
        {world with keys := remaining,teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 31 else 25) ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit reserve ∧
      FullImageKeyboardEnvironment out {world with keys := remaining,teletype := world.teletype++requests} (cursor+2) ∧
      TokenPrefixRep out scratch token ∧ out.regs .di = before.regs .di ∧
      out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+19)) ∧
      out.regs .ax = before.regs .dx ∧ out.regs .bp = key.word ∧
      readByteReg out .dl = normalizeEchoByte key.ascii ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      FullImageKeyboardMemoryFrame before out ∧ out.regs .sp = before.regs .sp ∧ out.regs .si = before.regs .si := by
  obtain ⟨count,returned,requests,run,current,characters,countEq,ip,sp,currentKeyboard,ax,bp,dl,frame,di,registers⟩ :=
    fullCompile_getToken_keyboard_queue_register_return compiled pre covered found entry
      keyboard.code keyboard.vector keyboard.queue available keyboard.stub
  have ds : before.segments .ds = 0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have returnedToken := frame.token_prefix tokenRep ds pre.room.upper high
  obtain ⟨next,out,nextFound,_,tail,outPre,outKeyboard,outIp,outToken,memory,segments,regs⟩ :=
    fullCompile_getToken_post_space_dispatch compiled current currentKeyboard found ip returnedToken
  have al : readByteReg returned .al = readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false]
    rw [ax]
  have finalIp : out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+19)) := by
    rw [al] at outIp
    exact outIp
  have finalFrame : FullImageKeyboardMemoryFrame before out := by
    refine ⟨segments.trans frame.segments,?_⟩
    intro point cursorOutside stackOutside
    rw [memory]
    exact frame.bytes point cursorOutside stackOutside
  refine ⟨next,out,count+3,requests,nextFound,?_,?_,outPre,outKeyboard,outToken,
    (congrFun regs .di).trans di,finalIp,(congrFun regs .ax).trans ax,
    (congrFun regs .bp).trans bp,?_,characters,finalFrame,(congrFun regs .sp).trans sp,
    (congrFun regs .si).trans (registers .si (by decide) (by decide) (by decide) (by decide))⟩
  · simpa using bios_execution_append run tail
  · rw [countEq]
    split <;> rfl
  · simpa only [readByteReg,regs] using dl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_post_space_registers
