import SlispCompiler.Correctness.FullImageGcReadPrintBridge
import SlispCompiler.Correctness.FullRemainingPatchedRuntime
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-- The fixed beginning of the actual native GC wrapper emitted at label 7. -/
def nativeGcWrapperHead : List Asm :=
  [.label 7] ++ Full.stackGuard ++
    [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
      .jump (Full.rawLabel 308)]

private theorem resultMap_gcWrapperHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeConsHeapRouteHead ++ nativeGcWrapperHead ++ after)) <$> run =
      .ok items) :
    ∃ before after, items = before ++ nativeConsHeapRouteHead ++
      nativeGcWrapperHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before,after,by simp [List.append_assoc]⟩

private theorem resultBindMap_gcWrapperHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeConsHeapRouteHead ++ nativeGcWrapperHead ++ after)) <$> run value) =
        .ok items) :
    ∃ before after, items = before ++ nativeConsHeapRouteHead ++
      nativeGcWrapperHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_gcWrapperHead built

theorem buildNativeAssemblyBody_gcWrapperHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGcWrapperHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  obtain ⟨before,after,shape⟩ := resultBindMap_gcWrapperHead (by
    simpa [nativeGcWrapperHead,nativeConsHeapRouteHead,nativeConsHead,
      List.append_assoc] using built)
  exact ⟨before ++ nativeConsHeapRouteHead,after,by
    simpa [List.append_assoc] using shape⟩

theorem buildNativeAssembly_gcWrapperHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGcWrapperHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,bodyEq⟩ :=
      buildNativeAssemblyBody_gcWrapperHead bodyResult
    refine ⟨Full.nativeEntryAssembly source ++ before,after,?_⟩
    rw [bodyEq]
    simp [List.append_assoc]

/-- Successful assembly resolves label 7 and emits its exact stack-limit CMP. -/
theorem assemble_nativeGc_label7_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 7 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 4 =
        [0x3b,0x26,0xfc,0xff].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_gcWrapperHead built
  have labelShape : items = before ++ .label 7 ::
      .bytes [0x3b,0x26,0xfc,0xff] ::
      .branch .below 3 ::
      ([aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308)] ++ after) := by
    simpa [nativeGcWrapperHead,Full.stackGuard,List.append_assoc] using shape
  exact assemble_label_literal_bytes
    (literal := [0x3b,0x26,0xfc,0xff]) labelShape assembled

def NativeGcGuardCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 7 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 4 =
      [0x3b,0x26,0xfc,0xff].map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGcGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGcGuardCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGcGuardCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGc_label7_bytes]

theorem fullCompile_nativeGcGuardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeGcGuardCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGcGuardCode_satisfies source) compiled

def NativeGcGuardLoaded (image : Image) (machine : State)
    (target : Nat) : Prop := NativeConsGuardLoaded image machine target

theorem nativeGcGuardLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (guard : (image.code.drop (target-image.layout.codeStart)).take 4 =
      [0x3b,0x26,0xfc,0xff].map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeGcGuardLoaded image machine target := by
  intro i byte selected
  have bound : i < 4 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have guard' : (image.code.drop (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
    simpa using guard
  have same := congrArg (fun bytes : List Byte => bytes[i]?) guard'
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [NativeGcGuardLoaded,NativeConsGuardLoaded,address] using memoryByte

def fullImageGcPatchAfter (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false
    (.jumpRelative (BitVec.ofNat 16 (target+65536-307))) 3 machine

/-- The actual patched GC near jump is a pure control frame for the generalized
    full-image procedure contract.  Semantic state, and hence its ordered
    event contract, is unchanged. -/
theorem FullImageCallPre.gcPatch_frame {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr} {target : Nat}
    (pre : FullImageCallPre image semantic machine limit reserve environment) :
    FullImageCallPre image semantic (fullImageGcPatchAfter machine target)
      limit reserve environment := by
  have frame : EvalReadOnly machine (fullImageGcPatchAfter machine target) := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have evaluation : EvalMemoryRep semantic.eval
      (fullImageGcPatchAfter machine target) :=
    eval_readonly_memory pre.representation.runtime.evaluation frame
  have representation : RuntimeSpareRep semantic
      (fullImageGcPatchAfter machine target) limit :=
    runtime_spare_readonly_rep pre.representation evaluation
      frame.memory frame.segments
  have room : RuntimeStackRoom semantic
      (fullImageGcPatchAfter machine target) limit reserve := by
    rcases pre.room with ⟨lower,upper,spare,atomic⟩
    exact ⟨lower,upper,spare,atomic⟩
  apply fullImageCallPre_control_frame pre representation room
  · intro i byte selected
    rw [frame.memory]
    exact pre.nativeCode i byte selected
  · intro offset byte selected
    rw [frame.memory]
    exact pre.runtimeWrites offset byte selected
  · rcases pre.patchedRuntime with ⟨byte,members,loaded⟩
    refine ⟨byte,members,?_⟩
    intro offset bound
    rw [frame.memory]
    exact loaded offset bound
  · exact frame.segments
  · exact congrFun frame.registers .bx
  · exact frame.direction
  · exact congrFun frame.registers .dx

/-- From any genuine full-image procedure precondition at patched offset 304,
    the compiler-resolved E9 both executes and preserves that precondition at
    native label 7. -/
theorem FullImageCallPre.gcPatch_step {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic machine limit reserve environment)
    (ip : machine.ip = BitVec.ofNat 16 304) :
    ∃ target, lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Step machine (fullImageGcPatchAfter machine target) ∧
      FullImageCallPre image semantic (fullImageGcPatchAfter machine target)
        limit reserve environment := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 304) (length := 4) (label := 7) built (by simp)
  refine ⟨target,found,?_,pre.gcPatch_frame⟩
  change ArchitectureCore.Step machine
    (RuntimeCore.execute false
      (.jumpRelative (BitVec.ofNat 16 (target+65536-(304+3)))) 3 machine)
  apply patchedRuntime_selectedPatch_step
    (offset := 304) (length := 4) (label := 7) (target := target)
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (found := found) (lengthBound := by decide)
    (runtimeBound := by decide)
  · exact pre.runtimeWrites
  · exact pre.codeSegment
  · exact ip
  · intro runtime index built indexBound
    exact buildRuntime_gcPatch_getElem? found built (by omega)

/-- The concrete BIOS-loaded patched offset 304 takes one Step to label 7 and
    then executes the exact first stack-guard CMP from compiler native bytes. -/
theorem fullCompile_gcPatch_to_label7_cmp_steps {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Steps 2
        (fullCompileRuntimePatchState image 304)
        (RuntimeCore.execute false nativeConsCmpInstruction 4
          (fullCompileRuntimePatchAfter image 304 target)) := by
  obtain ⟨target,found,patchStep⟩ := fullCompile_gcPatch_step compiled
  obtain ⟨codeTarget,codeFound,baseBound,code⟩ :=
    fullCompile_nativeGcGuardCode compiled
  have same : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have loader := loaderCorrect text image compiled
  have loadedCode : CodeBytesLoaded image
      (fullCompileRuntimePatchAfter image 304 target) := by
    intro i byte selected
    simpa [fullCompileRuntimePatchAfter,fullCompileRuntimePatchState,
      RuntimeCore.execute,setIp] using
        loader.2.2.2.2.2.2.1 i byte selected
  have cs : (fullCompileRuntimePatchAfter image 304 target).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [fullCompileRuntimePatchAfter,fullCompileRuntimePatchState,
      RuntimeCore.execute,setIp] using loader.2.1
  have landing : (fullCompileRuntimePatchAfter image 304 target).ip =
      BitVec.ofNat 16 target := by
    exact resolvedRuntimePatch_execute_ip
      (fullCompileRuntimePatchState image 304) 304 target (by decide) rfl
  have guardLoaded := nativeGcGuardLoaded_of_code baseBound code loadedCode
  have cmpStep := nativeCons_label6_cmp_step guardLoaded cs landing
  exact ⟨target,found,.succ patchStep (.succ cmpStep (.zero _))⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_gcWrapperHead
#print axioms SlispCompiler.Correctness.assemble_nativeGc_label7_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeGcGuardCode
#print axioms SlispCompiler.Correctness.FullImageCallPre.gcPatch_frame
#print axioms SlispCompiler.Correctness.FullImageCallPre.gcPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_gcPatch_to_label7_cmp_steps
