import SlispCompiler.Correctness.FullImageReadSourceDispatch
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Live runtime patches enter the actual native READ continuations.
Aided by Muse Spark and Codex. -/
def fullImageReadNativePatched (before : State) (offset target : Nat) : State :=
  RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 (target+65536-(offset+3)))) 3 before

/-- A selected real patch executes on the current full-resource machine,
without reloading the image or replacing its mutable RAM. -/
theorem fullCompile_live_runtime_patch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve offset label target : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (entry : before.ip=BitVec.ofNat 16 offset) (bound : offset+3≤471)
    (found : lookupLabel image.labels label = .ok target)
    (pointwise : ∀ {runtime : Array Nat} {index : Nat},
      Full.buildRuntime image.labels = .ok runtime → index<3 →
      runtime[offset+index]?=(resolvedRuntimePatchBytes offset 3 target)[index]?) :
    SectorLisp.X86.BiosExecution 1 before (fullImageReadNativePatched before offset target) world world [] ∧
    FullImageExecutionPre image semantic (fullImageReadNativePatched before offset target) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageReadNativePatched before offset target) world cursor ∧
    (fullImageReadNativePatched before offset target).ip=BitVec.ofNat 16 target ∧
    (fullImageReadNativePatched before offset target).memory=before.memory ∧
    (fullImageReadNativePatched before offset target).segments=before.segments ∧
    (fullImageReadNativePatched before offset target).regs=before.regs ∧
    (fullImageReadNativePatched before offset target).flags=before.flags := by
  have decoded := patchedRuntime_selectedPatch_decode (offset := offset) (length := 3) (label := label)
    (fullCompile_runtimeBuiltShape compiled) (fullCompile_loaderCertificate compiled).runtimeUnique
    pre.runtimeWrites pre.codeSegment entry found (Nat.le_refl _) bound pointwise
  have step : RuntimeCore.Step before (fullImageReadNativePatched before offset target) :=
    ArchitectureCore.base_step_restrict (architecture_base_decode_runtime decoded)
      ⟨.base (.jumpRelative (BitVec.ofNat 16 (target+65536-(offset+3)))),3,decoded,.base false _ 3 _⟩
  have memory : (fullImageReadNativePatched before offset target).memory=before.memory := rfl
  have segments : (fullImageReadNativePatched before offset target).segments=before.segments := rfl
  have regs : (fullImageReadNativePatched before offset target).regs=before.regs := rfl
  have flags : (fullImageReadNativePatched before offset target).flags=before.flags := rfl
  have post := pre.scratch_readonly compiled memory segments (congrFun regs .cx)
    (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) (congrArg Flags.direction flags)
  exact ⟨bios_execution_base_steps (.succ step (.zero _)) world,post,keyboard.memory_frame memory,
    resolvedRuntimePatch_execute_ip before offset target (by omega) entry,memory,segments,regs,flags⟩

/-- Source-classified raw288/189 entries execute their genuine patches to
native labels8/12, retaining the same live state and full resource contract. -/
theorem fullCompile_read_native_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (entry : before.ip=(if token=[40] then 288 else 189)) :
    ∃ target out, lookupLabel image.labels (if token=[40] then 8 else 12) = .ok target ∧
    SectorLisp.X86.BiosExecution 1 before out world world [] ∧
    FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
    out.ip=BitVec.ofNat 16 target ∧ out.memory=before.memory ∧ out.segments=before.segments ∧
    out.regs=before.regs ∧ out.flags=before.flags := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  by_cases opening : token=[40]
  · have raw : before.ip=288 := by simpa only [ite_eq_left opening] using entry
    obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset := 288) (length := 3) (label := 8) built (by simp)
    have actual := fullCompile_live_runtime_patch compiled pre keyboard raw (by decide) found
      (by intro runtime index built inside;exact buildRuntime_readPatch_getElem? found built inside)
    exact ⟨target,fullImageReadNativePatched before 288 target,by simpa only [ite_eq_left opening] using found,actual⟩
  · have raw : before.ip=189 := by simpa only [ite_eq_right opening] using entry
    obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset := 189) (length := 3) (label := 12) built (by simp)
    have actual := fullCompile_live_runtime_patch compiled pre keyboard raw (by decide) found
      (by intro runtime index built inside;exact buildRuntime_internPatch_getElem? found built inside)
    exact ⟨target,fullImageReadNativePatched before 189 target,by simpa only [ite_eq_right opening] using found,actual⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_live_runtime_patch
#print axioms SlispCompiler.Correctness.fullCompile_read_native_entry
