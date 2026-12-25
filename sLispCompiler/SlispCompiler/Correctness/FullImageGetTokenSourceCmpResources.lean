import SlispCompiler.Correctness.FullImageGetTokenSourceEntryResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Live stack guard comparison with source resources, not initial snapshots.
Aided by Muse Spark and Codex. -/
private theorem native_stack_cmp_direction (machine : State) :
    (RuntimeCore.execute false nativeConsCmpInstruction 4 machine).flags.direction = machine.flags.direction := rfl

private theorem native_stack_cmp_carry (machine : State) :
    (RuntimeCore.execute false nativeConsCmpInstruction 4 machine).flags.carry =
      decide ((machine.regs .sp).toNat < (loadWord machine .ds 0xfffc).toNat) := by
  rfl

private theorem source_patch_sp (machine : State) (target : Nat) :
    (fullImageGetTokenPatchedAfter machine target).regs .sp = machine.regs .sp-2 := by
  simpa only [fullImageGetTokenPatchedAfter,RuntimeCore.execute,setIp]
    using (get_object_token_call_registers machine).1

/-- Actual stack CMP changes arithmetic flags while preserving the complete
current resources, code, cache, original reserve and live RAM. -/
theorem FullImageExecutionPre.native_stack_cmp {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (RuntimeCore.execute false nativeConsCmpInstruction 4 before) limit reserve := by
  have regs := nativeCons_cmp_registers before
  exact pre.scratch_readonly (out := RuntimeCore.execute false nativeConsCmpInstruction 4 before)
    compiled (nativeCons_cmp_memory before) (nativeCons_cmp_segments before)
    (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx)
    (native_stack_cmp_direction before)

/-- Source READ's actual CALL, patch jump and native CMP retain full original
resources and queue at the SAME three-step endpoint. Carry is derived from
live DS:FFFC and the real caller SP, without an initial-data or large-reserve
premise. The comparison condition is a resource/environment bound, not an
assumed successful branch or scanner execution. -/
theorem fullCompile_getToken_source_cmp_resources {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Steps 3 machine (fullImageGetTokenGuardAfterCmp machine target) ∧
      FullImageExecutionPre image semantic (fullImageGetTokenGuardAfterCmp machine target) limit (reserve-2) ∧
      FullImageKeyboardEnvironment (fullImageGetTokenGuardAfterCmp machine target) world cursor ∧
      (fullImageGetTokenGuardAfterCmp machine target).flags.carry = false := by
  obtain ⟨target,found,_,landedPre,landedKeyboard,_,_,boundary⟩ :=
    fullCompile_getToken_source_entry_resources compiled pre keyboard
  obtain ⟨actual,actualFound,steps⟩ := fullCompile_getToken_native_label9_cmp compiled pre
  have same : actual = target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  have common := landedPre.native_stack_cmp compiled
  have ready := landedKeyboard.memory_frame
    (out := fullImageGetTokenGuardAfterCmp machine target)
    (nativeCons_cmp_memory (fullImageGetTokenPatchedAfter machine target))
  have lower : 2 ≤ (machine.regs .sp).toNat := by
    have lower := pre.toFullImageCallPre.room.lower
    omega
  refine ⟨target,found,steps,common,ready,?_⟩
  change (RuntimeCore.execute false nativeConsCmpInstruction 4 (fullImageGetTokenPatchedAfter machine target)).flags.carry = false
  have spNat : (machine.regs .sp-2).toNat = (machine.regs .sp).toNat-2 :=
    word_decrement_toNat (machine.regs .sp) 2 lower
  rw [native_stack_cmp_carry, boundary, source_patch_sp, spNat]
  have comparison : ¬ ((machine.regs .sp).toNat-2 < (loadWord machine .ds 0xfffc).toNat) := by omega
  simp only [comparison,decide_false]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.native_stack_cmp
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_cmp_resources
