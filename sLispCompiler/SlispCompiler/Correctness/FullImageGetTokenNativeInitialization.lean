import SlispCompiler.Correctness.FullImageReaderGuardLive
import SlispCompiler.Correctness.FullImageGetTokenSourceInitialization
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Current native9 entry, independent of its caller; aided by Muse Spark and Codex. -/
def fullImageGetTokenNativeInitialized (before : State) : State :=
  getTokenEnter (fullImageReaderGuardReady before)

/-- The genuine native9 stack guard and MOV DI,CX execute in four BIOS
steps on current RAM. All caller words and live boundary/buffer words survive;
no original182 entry, environment DX or assumed child success is required. -/
theorem fullCompile_getToken_native_initialization {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 9=.ok target) (entry : before.ip=BitVec.ofNat 16 target)
    (safe : (loadWord before .ds 0xfffc).toNat≤(before.regs .sp).toNat) :
    let out := fullImageGetTokenNativeInitialized before
    SectorLisp.X86.BiosExecution 4 before out world world [] ∧
    FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
    out.ip=BitVec.ofNat 16 (target+14) ∧ out.regs .di=encodeCell semantic.eval.data.next ∧
    TokenPrefixRep out (32768+4*semantic.eval.data.next) [] ∧ lookupLabel image.labels 20=.ok (target+14) ∧
    out.memory=before.memory ∧ out.segments=before.segments ∧
    (∀ reg,reg≠.di → out.regs reg=before.regs reg) ∧
    (∀ offset : Word, loadWord out .ss offset=loadWord before .ss offset) := by
  obtain ⟨actual,actualFound,base,whole⟩ := fullCompile_nativeGetTokenGuardNormalCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨_,guard,guardPre,guardQueue,guardIp,guardMemory,guardSegments,guardRegs,_⟩ :=
    fullCompile_reader_guard_live compiled pre keyboard base whole entry safe
  obtain ⟨actual,actualFound,initBase,window,nextFound⟩ := fullCompile_getToken_initialization_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  let middle := fullImageReaderGuardReady before
  let out := fullImageGetTokenNativeInitialized before
  have relative : target+12-image.layout.codeStart=target-image.layout.codeStart+12 := by omega
  have init : RuntimeCore.Step middle out :=
    fullImage_literal_two_runtime_step (before := middle) (target := target+12) (instruction := getTokenSiteInstruction .enter)
      (b0 := 0x89) (b1 := 0xcf) (by omega) (by simpa only [relative] using window)
      guardPre.nativeCode guardPre.codeSegment guardIp (by decide) (by decide) (by intro tail;rfl)
  have outPre := guardPre.native_token_initialize compiled
  have initMemory : out.memory=middle.memory := rfl
  have initSegments : out.segments=middle.segments := rfl
  have memory := initMemory.trans guardMemory
  have segments := initSegments.trans guardSegments
  have other (reg : Reg) (different : reg≠.di) : out.regs reg=before.regs reg := by
    change (if reg=.di then middle.regs .cx else middle.regs reg)=_
    rw [ite_eq_right different,guardRegs]
  have ip : out.ip=BitVec.ofNat 16 (target+14) := by
    change middle.ip+2=_
    rw [guardIp]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2
  have di : out.regs .di=encodeCell semantic.eval.data.next :=
    guardPre.representation.runtime.evaluation.heap.frontier
  have capacity := guardPre.representation.runtime.evaluation.heap.capacity
  have empty : TokenPrefixRep out (32768+4*semantic.eval.data.next) [] := by
    refine ⟨by simp only [List.length_nil];omega,?_,?_⟩
    · intro byte member;cases member
    · intro index bound;simp at bound
  refine ⟨?_,outPre,guardQueue.memory_frame initMemory,ip,di,empty,nextFound,memory,segments,other,?_⟩
  · simpa using bios_execution_append guard (bios_execution_base_steps (.succ init (.zero _)) world)
  · intro offset
    change read16 out.memory (physical (out.segments .ss) offset)=_
    rw [memory,segments]
    rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_initialization
