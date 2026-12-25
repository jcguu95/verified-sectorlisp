import SlispCompiler.Correctness.FullImageGetTokenLookResources
import SlispCompiler.Correctness.FullImageLiteralRuntimeSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual relocated lookahead RuntimeCore steps; aided by Muse Spark and Codex. -/
private theorem look_frame (before : State) :
    (getTokenLoopLook before).memory = before.memory ∧
    (getTokenLoopLook before).segments = before.segments ∧
    (getTokenLoopLook before).flags = before.flags ∧
    (∀ reg, reg ≠ .ax → (getTokenLoopLook before).regs reg = before.regs reg) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro reg apart
  exact writeByteReg_other_word before .al _ reg apart

private theorem cmp_frame (before : State) :
    (getTokenLoopSpace before).memory = (getTokenLoopLook before).memory ∧
    (getTokenLoopSpace before).segments = (getTokenLoopLook before).segments ∧
    (getTokenLoopSpace before).regs = (getTokenLoopLook before).regs ∧
    (getTokenLoopSpace before).flags.direction = (getTokenLoopLook before).flags.direction := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Actual relocated label20 reaches the real JBE, with AL and condition
computed from the current DL. The endpoint retains RAM/queue/resources/DI. -/
theorem fullCompile_getToken_look_compare_runtime {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 target) :
    RuntimeCore.Steps 2 before (getTokenLoopSpace before) ∧
    FullImageExecutionPre image semantic (getTokenLoopSpace before) limit reserve ∧
    FullImageKeyboardEnvironment (getTokenLoopSpace before) world cursor ∧
    (getTokenLoopSpace before).ip = BitVec.ofNat 16 (target+4) ∧
    readByteReg (getTokenLoopSpace before) .al = readByteReg before .dl ∧
    conditionHolds (getTokenLoopSpace before).flags .belowOrEqual = decide ((readByteReg before .dl).toNat ≤ 32) ∧
    (getTokenLoopSpace before).memory = before.memory ∧
    (getTokenLoopSpace before).regs .di = before.regs .di := by
  obtain ⟨actual,next,actualFound,_,base,window,_⟩ := fullCompile_getToken_look_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have firstWindow := congrArg (List.take 2) window
  have secondWindow := congrArg (fun bytes : List Byte => (bytes.drop 2).take 2) window
  have look := look_frame before
  have cmp := cmp_frame before
  have lookCode : CodeBytesLoaded image (getTokenLoopLook before) := by
    simpa only [CodeBytesLoaded,look.1,look.2.1] using pre.nativeCode
  have lookCs := (congrFun look.2.1 .cs).trans pre.codeSegment
  have lookIp : (getTokenLoopLook before).ip = BitVec.ofNat 16 (target+2) := by
    change before.ip+2 = _
    rw [entry]
    exact BitVec.ofNat_add_ofNat target 2
  have relative : target+2-image.layout.codeStart = target-image.layout.codeStart+2 := by omega
  have first : RuntimeCore.Step before (getTokenLoopLook before) :=
    fullImage_literal_two_runtime_step base (by simpa [List.take_take] using firstWindow) pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by intro tail;rfl)
  have second : RuntimeCore.Step (getTokenLoopLook before) (getTokenLoopSpace before) :=
    fullImage_literal_two_runtime_step (by omega) (by simpa [List.drop_take,List.take_take,List.drop_drop,relative] using secondWindow)
      lookCode lookCs lookIp (by decide) (by decide) (by intro tail;rfl)
  have finalIp : (getTokenLoopSpace before).ip = BitVec.ofNat 16 (target+4) := by
    change (getTokenLoopLook before).ip+2 = _
    rw [lookIp]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  have character : readByteReg (getTokenLoopLook before) .al = readByteReg before .dl := readByteReg_write_same before .al _
  have finalCharacter : readByteReg (getTokenLoopSpace before) .al = readByteReg before .dl := by
    simpa only [readByteReg,cmp.2.2.1] using character
  have below : conditionHolds (getTokenLoopSpace before).flags .belowOrEqual = decide ((readByteReg before .dl).toNat ≤ 32) := by
    change conditionHolds (byteAluFlags .cmp (readByteReg (getTokenLoopLook before) .al) (BitVec.ofNat 8 32) (getTokenLoopLook before).flags) .belowOrEqual = _
    rw [character]
    exact token_byte_cmp_below _ _ _
  have memory := cmp.1.trans look.1
  exact ⟨.succ first (.succ second (.zero _)),pre.native_token_look_compare compiled,
    keyboard.memory_frame memory,finalIp,finalCharacter,below,memory,
    (congrFun cmp.2.2.1 .di).trans (look.2.2.2 .di (by decide))⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_compare_runtime
