import SlispCompiler.Correctness.FullImageLiteralRuntimeSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual post-keyboard comparison retains the current scanner resources.
Aided by Muse Spark and Codex. -/
def nativeGetTokenPostSpaceCompared (before : State) : State :=
  RuntimeCore.execute false (getTokenSiteInstruction .spaceAgain) 2 before
private theorem compare_frame (before : State) :
    (nativeGetTokenPostSpaceCompared before).memory = before.memory ∧
    (nativeGetTokenPostSpaceCompared before).segments = before.segments ∧
    (nativeGetTokenPostSpaceCompared before).regs = before.regs ∧
    (nativeGetTokenPostSpaceCompared before).flags.direction = before.flags.direction := ⟨rfl,rfl,rfl,rfl⟩

/-- Actual emitted CMP AL,32 has a real empty-event BIOS trace, preserves all
registers and full resources, and computes the current AL decision. -/
theorem fullCompile_getToken_post_space_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+9)) :
    RuntimeCore.Step before (nativeGetTokenPostSpaceCompared before) ∧
    SectorLisp.X86.BiosExecution 1 before (nativeGetTokenPostSpaceCompared before) world world [] ∧
    FullImageExecutionPre image semantic (nativeGetTokenPostSpaceCompared before) limit reserve ∧
    FullImageKeyboardEnvironment (nativeGetTokenPostSpaceCompared before) world cursor ∧
    (nativeGetTokenPostSpaceCompared before).ip = BitVec.ofNat 16 (target+11) ∧
    conditionHolds (nativeGetTokenPostSpaceCompared before).flags .belowOrEqual = decide ((readByteReg before .al).toNat ≤ 32) ∧
    (nativeGetTokenPostSpaceCompared before).memory = before.memory ∧
    (nativeGetTokenPostSpaceCompared before).segments = before.segments ∧
    (nativeGetTokenPostSpaceCompared before).regs = before.regs := by
  obtain ⟨actual,next,actualFound,_,base,whole⟩ := fullCompile_getToken_post_space_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have window := congrArg (List.take 2) whole
  have relative : target+9-image.layout.codeStart = target-image.layout.codeStart+9 := by omega
  have step : RuntimeCore.Step before (nativeGetTokenPostSpaceCompared before) :=
    fullImage_literal_two_runtime_step (b0 := 0x3c) (b1 := 0x20) (by omega)
      (by simpa [relative,List.take_take] using window)
      pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by intro tail;rfl)
  have frame := compare_frame before
  have post := pre.scratch_readonly (out := nativeGetTokenPostSpaceCompared before) compiled frame.1 frame.2.1
    (congrFun frame.2.2.1 .cx) (congrFun frame.2.2.1 .bp) (congrFun frame.2.2.1 .sp)
    (congrFun frame.2.2.1 .bx) frame.2.2.2
  have ip : (nativeGetTokenPostSpaceCompared before).ip = BitVec.ofNat 16 (target+11) := by
    change before.ip+2 = _
    rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+9) 2
  have below : conditionHolds (nativeGetTokenPostSpaceCompared before).flags .belowOrEqual = decide ((readByteReg before .al).toNat ≤ 32) := by
    change conditionHolds (byteAluFlags .cmp (readByteReg before .al) (BitVec.ofNat 8 32) before.flags) .belowOrEqual = _
    exact token_byte_cmp_below _ _ _
  exact ⟨step,bios_execution_base_steps (.succ step (.zero _)) world,post,
    keyboard.memory_frame frame.1,ip,below,frame.1,frame.2.1,frame.2.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_post_space_compare
