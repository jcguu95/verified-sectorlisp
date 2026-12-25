import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real label22 guard and terminal return, with source resources at one endpoint.
Aided by Muse Spark and Codex. -/
/-- The current label22 finish executes guard/store/exchange/RET in six actual
BIOS CPU steps. It constructs a genuine NUL token, restores the caller reserve,
retains the actual cache/queue/heap and returns to the real saved near word. -/
theorem fullCompile_getToken_finish_boundary {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 22 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat)
    (upper : (before.regs .sp).toNat+3 < 32768)
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat)
    (belowBoundary : (before.regs .di).toNat<65532) :
    ∃ out, SectorLisp.X86.BiosExecution 6 before out world world [] ∧
      FullImageExecutionPre image semantic out limit (reserve+2) ∧ FullImageKeyboardEnvironment out world cursor ∧
      ScratchTokenRep out scratch token ∧ out.ip = loadWord before .ss (before.regs .sp) ∧
      out.regs .sp = before.regs .sp+2 ∧ out.regs .di = before.regs .di ∧
      out.regs .ax = before.regs .si ∧ out.regs .si = before.regs .ax ∧ out.regs .bp = before.regs .bp ∧
      readByteReg out .dl = readByteReg before .dl ∧
      (∀ offset : Word, offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset) ∧ loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
  obtain ⟨ready,guard,readyPre,readyQueue,readyIp,memory,segments,regs⟩ :=
    fullCompile_getToken_finish_guard compiled pre keyboard found entry safe
  have readyToken : TokenPrefixRep ready scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    rw [memory,segments]
    exact tokenRep.bytes i inside
  have readyDestination : ready.regs .di = BitVec.ofNat 16 (scratch+token.length) := (congrFun regs .di).trans destination
  have readyScratch : 32768+4*semantic.eval.data.next ≤ (ready.regs .di).toNat := by rw [regs];exact heapScratch
  have readyUpper : (ready.regs .sp).toNat+3 < 32768 := by rw [regs];exact upper
  obtain ⟨tail,outPre,outQueue,outToken,outIp,sp,di,ax,si,bp,dl,caller⟩ :=
    fullCompile_getToken_terminate_return compiled readyPre readyQueue found readyIp readyToken readyDestination readyScratch readyUpper
  let out := nativeGetTokenReturned ready
  have wordFrame (offset : Word) : loadWord ready .ss offset = loadWord before .ss offset := by
    simp only [loadWord,memory,segments]
  have finalIp : out.ip = loadWord before .ss (before.regs .sp) := by
    rw [outIp,regs,wordFrame]
  have readyBelow : (ready.regs .di).toNat<(0xfffc : Word).toNat := by
    rw [regs]
    exact belowBoundary
  have ds := readyPre.representation.runtime.evaluation.heap.ds
  have boundary : loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
    change loadWord (getTokenTerminate ready) .ds 0xfffc=_
    rw [fullImage_token_terminate_upper_word ds readyBelow (by decide)]
    simp only [loadWord,memory,segments]
  refine ⟨out,by simpa using bios_execution_append guard tail,outPre,outQueue,outToken,finalIp,
    ?_,di.trans (congrFun regs .di),ax.trans (congrFun regs .si),si.trans (congrFun regs .ax),
    bp.trans (congrFun regs .bp),?_,?_,boundary⟩
  · rw [sp,regs]
  · simpa only [readByteReg,regs] using dl
  · intro offset bound
    exact (caller offset bound).trans (wordFrame offset)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_finish_boundary
