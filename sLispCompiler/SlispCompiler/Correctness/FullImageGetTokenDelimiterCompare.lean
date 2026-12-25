import SlispCompiler.Correctness.FullImageNativeBranchTrampoline
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual two delimiter comparisons, with real BIOS CPU steps and live resources.
Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_delimiter_bound {text : String} {image : Image} {target : Nat}
    (compiled : Full.compile text = .ok image) (found : lookupLabel image.labels 21 = .ok target) : target+40 ≤ 65536 := by
  obtain ⟨actual,next,actualFound,_,_,base,_,whole⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have length := congrArg List.length whole
  simp only [List.length_take,List.length_drop,List.length_map] at length
  have literalLength : ([0x80,0xfa,0x29,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+40)).length = 11 := by
    simp [relativeBytes,wordBytes]
  rw [literalLength] at length
  have bound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  omega

def nativeGetTokenDelimiterCompared (before : State) : State :=
  RuntimeCore.execute false (getTokenSiteInstruction .paren) 2 before
private theorem delimiter_frame (before : State) :
    (nativeGetTokenDelimiterCompared before).memory = before.memory ∧
    (nativeGetTokenDelimiterCompared before).segments = before.segments ∧
    (nativeGetTokenDelimiterCompared before).regs = before.regs ∧
    (nativeGetTokenDelimiterCompared before).flags.direction = before.flags.direction := ⟨rfl,rfl,rfl,rfl⟩

/-- Actual emitted CMP AL,32 has a real empty-event BIOS trace, preserves all
registers and full resources, and computes the current AL decision. -/
theorem fullCompile_getToken_delimiter_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+19)) :
    RuntimeCore.Step before (nativeGetTokenDelimiterCompared before) ∧
    SectorLisp.X86.BiosExecution 1 before (nativeGetTokenDelimiterCompared before) world world [] ∧
    FullImageExecutionPre image semantic (nativeGetTokenDelimiterCompared before) limit reserve ∧
    FullImageKeyboardEnvironment (nativeGetTokenDelimiterCompared before) world cursor ∧
    (nativeGetTokenDelimiterCompared before).ip = BitVec.ofNat 16 (target+21) ∧
    conditionHolds (nativeGetTokenDelimiterCompared before).flags .belowOrEqual = decide ((readByteReg before .al).toNat ≤ 41) ∧
    (nativeGetTokenDelimiterCompared before).memory = before.memory ∧
    (nativeGetTokenDelimiterCompared before).segments = before.segments ∧
    (nativeGetTokenDelimiterCompared before).regs = before.regs := by
  obtain ⟨actual,next,actualFound,_,_,base,whole,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have window := congrArg (List.take 2) whole
  have relative : target+19-image.layout.codeStart = target-image.layout.codeStart+19 := by omega
  have step : RuntimeCore.Step before (nativeGetTokenDelimiterCompared before) :=
    fullImage_literal_two_runtime_step (b0 := 0x3c) (b1 := 0x29) (by omega)
      (by simpa [relative,List.take_take] using window)
      pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by intro tail;rfl)
  have frame := delimiter_frame before
  have post := pre.scratch_readonly (out := nativeGetTokenDelimiterCompared before) compiled frame.1 frame.2.1
    (congrFun frame.2.2.1 .cx) (congrFun frame.2.2.1 .bp) (congrFun frame.2.2.1 .sp)
    (congrFun frame.2.2.1 .bx) frame.2.2.2
  have ip : (nativeGetTokenDelimiterCompared before).ip = BitVec.ofNat 16 (target+21) := by
    change before.ip+2 = _
    rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+19) 2
  have below : conditionHolds (nativeGetTokenDelimiterCompared before).flags .belowOrEqual = decide ((readByteReg before .al).toNat ≤ 41) := by
    change conditionHolds (byteAluFlags .cmp (readByteReg before .al) (BitVec.ofNat 8 41) before.flags) .belowOrEqual = _
    exact token_byte_cmp_below _ _ _
  exact ⟨step,bios_execution_base_steps (.succ step (.zero _)) world,post,
    keyboard.memory_frame frame.1,ip,below,frame.1,frame.2.1,frame.2.2.1⟩
def nativeGetTokenLookParenCompared (before : State) : State :=
  RuntimeCore.execute false (getTokenSiteInstruction .lookParen) 3 before
private theorem look_paren_frame (before : State) :
    (nativeGetTokenLookParenCompared before).memory = before.memory ∧
    (nativeGetTokenLookParenCompared before).segments = before.segments ∧
    (nativeGetTokenLookParenCompared before).regs = before.regs ∧
    (nativeGetTokenLookParenCompared before).flags.direction = before.flags.direction := ⟨rfl,rfl,rfl,rfl⟩

/-- Actual emitted CMP AL,32 has a real empty-event BIOS trace, preserves all
registers and full resources, and computes the current AL decision. -/
theorem fullCompile_getToken_look_paren_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+29)) :
    RuntimeCore.Step before (nativeGetTokenLookParenCompared before) ∧
    SectorLisp.X86.BiosExecution 1 before (nativeGetTokenLookParenCompared before) world world [] ∧
    FullImageExecutionPre image semantic (nativeGetTokenLookParenCompared before) limit reserve ∧
    FullImageKeyboardEnvironment (nativeGetTokenLookParenCompared before) world cursor ∧
    (nativeGetTokenLookParenCompared before).ip = BitVec.ofNat 16 (target+32) ∧
    conditionHolds (nativeGetTokenLookParenCompared before).flags .above = decide (41 < (readByteReg before .dl).toNat) ∧
    (nativeGetTokenLookParenCompared before).memory = before.memory ∧
    (nativeGetTokenLookParenCompared before).segments = before.segments ∧
    (nativeGetTokenLookParenCompared before).regs = before.regs := by
  obtain ⟨actual,next,actualFound,_,_,base,_,whole⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have window := congrArg (List.take 3) whole
  have relative : target+29-image.layout.codeStart = target-image.layout.codeStart+29 := by omega
  have step : RuntimeCore.Step before (nativeGetTokenLookParenCompared before) :=
    fullImage_literal_three_runtime_step (b0 := 0x80) (b1 := 0xfa) (b2 := 0x29) (by omega)
      (by simpa [relative,List.take_take] using window)
      pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by decide) (by intro tail;rfl)
  have frame := look_paren_frame before
  have post := pre.scratch_readonly (out := nativeGetTokenLookParenCompared before) compiled frame.1 frame.2.1
    (congrFun frame.2.2.1 .cx) (congrFun frame.2.2.1 .bp) (congrFun frame.2.2.1 .sp)
    (congrFun frame.2.2.1 .bx) frame.2.2.2
  have ip : (nativeGetTokenLookParenCompared before).ip = BitVec.ofNat 16 (target+32) := by
    change before.ip+3 = _
    rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+29) 3
  have below : conditionHolds (nativeGetTokenLookParenCompared before).flags .above = decide (41 < (readByteReg before .dl).toNat) := by
    change conditionHolds (byteAluFlags .cmp (readByteReg before .dl) (BitVec.ofNat 8 41) before.flags) .above = _
    exact token_byte_cmp_above _ _ _
  exact ⟨step,bios_execution_base_steps (.succ step (.zero _)) world,post,
    keyboard.memory_frame frame.1,ip,below,frame.1,frame.2.1,frame.2.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_delimiter_bound
#print axioms SlispCompiler.Correctness.fullCompile_getToken_delimiter_compare
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_paren_compare
