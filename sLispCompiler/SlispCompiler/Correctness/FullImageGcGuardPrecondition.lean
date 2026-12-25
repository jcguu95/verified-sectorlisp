import SlispCompiler.Correctness.FullImageGcWrapperRoute
import SlispCompiler.Correctness.FullStackGuardNoCarry

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-- Procedure-specific resources needed to choose the successful label-7
    stack guard.  The data-byte view supplies the actual compiler boundary
    word; the reserve lower bound turns the shared stack-room contract into
    the concrete unsigned guard inequality. -/
structure FullImageGcGuardPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop extends
    FullImageCallPre image semantic machine limit reserve environment where
  dataBytes : DataBytesLoaded image machine
  guardReserve : 15904 ≤ reserve

/-- The instruction-level contract actually needed from patched raw304
through the label-7 stack guard and the following `CMP DI,DX` branch.  It is
deliberately independent of the semantic Eval representation: recursive GC
entries already own all of these concrete facts, but cannot manufacture the
stronger `FullImageGcDiPre` without circularly assuming an Eval state. -/
structure FullImageGcRaw304Pre (image : Image) (machine : State)
    (candidateWord thresholdWord : Word) : Prop where
  nativeCode : CodeBytesLoaded image machine
  runtimeWrites : RuntimePatchesLoaded image machine
  dataBytes : DataBytesLoaded image machine
  codeSegment : machine.segments .cs =
    BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds =
    BitVec.ofNat 16 image.layout.segment
  ip : machine.ip = BitVec.ofNat 16 304
  stackFloor : 16416 ≤ (machine.regs .sp).toNat
  candidate : machine.regs .di = candidateWord
  threshold : machine.regs .dx = thresholdWord

/-- The raw304 contract reconstructs the compiler's concrete stack-boundary
word without appealing to any semantic Eval representation. -/
theorem FullImageGcRaw304Pre.boundary_word {text : String} {image : Image}
    {machine : State} {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord) :
    loadWord machine .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
  have members := fullCompile_stackBoundary_bytes compiled
  have low := pre.dataBytes 65532 (BitVec.ofNat 8 0x20) members.1
  have high := pre.dataBytes 65533 (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65532) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65533) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [pre.dataSegment,segment,nextAddress,low,high]
  rfl

/-- The compiler-resolved patched raw304 jump needs only the concrete byte and
CS facts recorded by `FullImageGcRaw304Pre`. -/
theorem FullImageGcRaw304Pre.gcPatch_step {text : String} {image : Image}
    {machine : State} {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord) :
    ∃ target, lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Step machine (fullImageGcPatchAfter machine target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 304) (length := 4) (label := 7) built (by simp)
  refine ⟨target,found,?_⟩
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
  · exact pre.ip
  · intro runtime index built indexBound
    exact buildRuntime_gcPatch_getElem? found built (by omega)

/-- Any control/read-only frame preserves the procedure-specific GC entry
    resources, including the loader-backed data-byte view. -/
theorem FullImageGcGuardPre.readonly_frame {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before after : State}
    {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageGcGuardPre image semantic before limit reserve environment)
    (frame : EvalReadOnly before after) :
    FullImageGcGuardPre image semantic after limit reserve environment := by
  have evaluation : EvalMemoryRep semantic.eval after :=
    eval_readonly_memory pre.toFullImageCallPre.representation.runtime.evaluation frame
  have representation : RuntimeSpareRep semantic after limit :=
    runtime_spare_readonly_rep pre.toFullImageCallPre.representation evaluation
      frame.memory frame.segments
  have room : RuntimeStackRoom semantic after limit reserve := by
    rcases pre.toFullImageCallPre.room with ⟨lower,upper,spare,atomic⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [frame.registers]
      exact lower
    · rw [frame.registers]
      exact upper
    · rw [frame.registers]
      exact spare
    · intro symbol car cdr defined
      rw [frame.registers]
      exact atomic symbol car cdr defined
  have call : FullImageCallPre image semantic after limit reserve environment := by
    apply fullImageCallPre_control_frame pre.toFullImageCallPre
      representation room
    · intro i byte selected
      rw [frame.memory]
      exact pre.toFullImageCallPre.nativeCode i byte selected
    · intro offset byte selected
      rw [frame.memory]
      exact pre.toFullImageCallPre.runtimeWrites offset byte selected
    · rcases pre.toFullImageCallPre.patchedRuntime with
        ⟨byte,members,loaded⟩
      refine ⟨byte,members,?_⟩
      intro offset bound
      rw [frame.memory]
      exact loaded offset bound
    · exact frame.segments
    · exact congrFun frame.registers .bx
    · exact frame.direction
    · exact congrFun frame.registers .dx
  refine ⟨call,?_,pre.guardReserve⟩
  intro offset byte selected
  rw [frame.memory]
  exact pre.dataBytes offset byte selected

/-- The patched E9 is one instance of the general read-only preservation
    theorem, so no additional GC resource is consumed before label 7. -/
theorem FullImageGcGuardPre.gcPatch_frame {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr} {target : Nat}
    (pre : FullImageGcGuardPre image semantic machine limit reserve environment) :
    FullImageGcGuardPre image semantic (fullImageGcPatchAfter machine target)
      limit reserve environment := by
  apply pre.readonly_frame
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The explicit reserve lower bound and the shared stack-room lower bound
    imply the exact unsigned stack floor used by the compiled guard. -/
theorem FullImageGcGuardPre.stack_floor {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageGcGuardPre image semantic machine limit reserve environment) :
    16416 ≤ (machine.regs .sp).toNat := by
  have lower := pre.toFullImageCallPre.room.lower
  have reserveLower := pre.guardReserve
  omega

/-- The compiler's actual DS:FFFC bytes reconstruct the guard word in every
    state satisfying the procedure-specific loaded-data contract. -/
theorem FullImageGcGuardPre.boundary_word {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcGuardPre image semantic machine limit reserve environment) :
    loadWord machine .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
  have members := fullCompile_stackBoundary_bytes compiled
  have low := pre.dataBytes 65532 (BitVec.ofNat 8 0x20) members.1
  have high := pre.dataBytes 65533 (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have ds := pre.toFullImageCallPre.dataSegment
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65532) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65533) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [ds,segment,nextAddress,low,high]
  rfl

/-- Exact fixed bytes through the successful E9 +3 arm of label 7. -/
def NativeGcStackGuardCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 7 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
        (BitVec.ofNat 8)

theorem assemble_nativeGc_stackGuard_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 7 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
          (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_gcWrapperHead built
  have labelShape : items = before ++ .label 7 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 ::
      ([aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308)] ++ after) := by
    simpa [nativeGcWrapperHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,branchTarget,found,branchFound,baseBound,position,
    six,twelve⟩ := assemble_label_literal_branch_prefix labelShape assembled
  refine ⟨target,found,baseBound,?_⟩
  have prefixEq := congrArg (List.take 9) twelve
  simpa [List.take_take,branchOpcode] using prefixEq

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGcStackGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeGcStackGuardCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGcStackGuardCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGc_stackGuard_bytes]

theorem fullCompile_nativeGcStackGuardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeGcStackGuardCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGcStackGuardCode_satisfies source) compiled

def fullImageGcGuardAfterCmp (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsCmpInstruction 4
    (fullImageGcPatchAfter machine target)

def fullImageGcGuardAfterBranch (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (fullImageGcGuardAfterCmp machine target)

def fullImageGcGuardAfterSkip (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardSkipInstruction 3
    (fullImageGcGuardAfterBranch machine target)

set_option maxHeartbeats 4000000 in
/-- The successful four-step patched-entry/stack-guard trace depends only on
the concrete raw304 contract.  In particular, it does not consume an Eval
representation or infer one from a successful history. -/
theorem FullImageGcRaw304Pre.gcPatch_guard_success
    {text : String} {image : Image} {machine : State}
    {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord) :
    ∃ target, lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Steps 4 machine
        (fullImageGcGuardAfterSkip machine target) ∧
      (fullImageGcGuardAfterSkip machine target).ip =
        BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) := by
  obtain ⟨target,found,patchStep⟩ := pre.gcPatch_step compiled
  obtain ⟨codeTarget,codeFound,baseBound,code⟩ :=
    fullCompile_nativeGcStackGuardCode compiled
  have same : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let afterPatch := fullImageGcPatchAfter machine target
  let afterCmp := fullImageGcGuardAfterCmp machine target
  let afterBranch := fullImageGcGuardAfterBranch machine target
  let afterSkip := fullImageGcGuardAfterSkip machine target
  have codeSix : (image.code.drop
      (target-image.layout.codeStart)).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
    have selected := congrArg (List.take 6) code
    simpa [List.take_take] using selected
  have codeFour : (image.code.drop
      (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
    have selected := congrArg (List.take 4) code
    simpa [List.take_take] using selected
  have codeSkip : (image.code.drop
      ((target-image.layout.codeStart)+6)).take 3 =
      [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00] := by
    have selected := congrArg (fun bytes => (bytes.drop 6).take 3) code
    simpa [List.drop_take,List.take_take,List.drop_drop,Nat.add_comm] using selected
  have patchCode : CodeBytesLoaded image afterPatch := by
    intro i byte selected
    change afterPatch.memory _ = byte
    rw [show afterPatch.memory = machine.memory by rfl]
    exact pre.nativeCode i byte selected
  have patchCs : afterPatch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterPatch.segments .cs = _
    rw [show afterPatch.segments = machine.segments by rfl]
    exact pre.codeSegment
  have landing : afterPatch.ip = BitVec.ofNat 16 target :=
    resolvedRuntimePatch_execute_ip machine 304 target (by decide) pre.ip
  have cmpStep : ArchitectureCore.Step afterPatch afterCmp := by
    exact nativeCons_label6_cmp_step
      (nativeGcGuardLoaded_of_code baseBound codeFour patchCode)
      patchCs landing
  have boundary : loadWord afterPatch .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
    change read16 afterPatch.memory
      (physical (afterPatch.segments .ds) (BitVec.ofNat 16 0xfffc)) = _
    rw [show afterPatch.memory = machine.memory by rfl,
      show afterPatch.segments = machine.segments by rfl]
    exact pre.boundary_word compiled
  have carry : afterCmp.flags.carry = false := by
    change decide ((afterPatch.regs .sp).toNat <
      (loadWord afterPatch .ds (BitVec.ofNat 16 0xfffc)).toNat) = false
    rw [boundary,show afterPatch.regs = machine.regs by rfl]
    simp [show ¬ (machine.regs .sp).toNat < 16416 by
      have floor := pre.stackFloor
      omega]
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+4) := by
    change afterPatch.ip + BitVec.ofNat 16 4 = _
    rw [landing]
    exact BitVec.ofNat_add_ofNat target 4
  have cmpCode : CodeBytesLoaded image afterCmp := by
    intro i byte selected
    change afterCmp.memory _ = byte
    rw [show afterCmp.memory = afterPatch.memory by rfl]
    exact patchCode i byte selected
  have cmpCs : afterCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterCmp.segments .cs = _
    rw [show afterCmp.segments = afterPatch.segments by rfl]
    exact patchCs
  have branchStep : ArchitectureCore.Step afterCmp afterBranch := by
    exact nativeCons_label6_guardBranch_step
      (nativeConsGuardBranchLoaded_of_code baseBound codeSix cmpCode)
      cmpCs ipCmp
  have ipBranch : afterBranch.ip = BitVec.ofNat 16 (target+6) :=
    nativeCons_guardBranch_ip_of_not_carry ipCmp carry
  have branchCode : CodeBytesLoaded image afterBranch := by
    intro i byte selected
    change afterBranch.memory _ = byte
    rw [show afterBranch.memory = afterCmp.memory by
      exact nativeCons_guardBranch_memory afterCmp]
    exact cmpCode i byte selected
  have branchCs : afterBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterBranch.segments .cs = _
    rw [show afterBranch.segments = afterCmp.segments by
      exact nativeCons_guardBranch_segments afterCmp]
    exact cmpCs
  have skipStep : ArchitectureCore.Step afterBranch afterSkip := by
    exact nativeCons_guardSkip_step
      (nativeConsGuardSkipLoaded_of_code baseBound codeSkip branchCode)
      branchCs ipBranch
  have ipSkip : afterSkip.ip =
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) :=
    nativeCons_guardSkip_ip ipBranch
  refine ⟨target,found,?_,ipSkip⟩
  exact .succ patchStep (.succ cmpStep (.succ branchStep
    (.succ skipStep (.zero _))))

/-- The actual patched GC entry, label-7 CMP, conditional branch, and its
    successful E9 +3 arm execute in order.  The final IP is exactly the next
    `CMP DI,DX`; the procedure-specific resource contract remains available. -/
theorem FullImageGcGuardPre.gcPatch_guard_success {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcGuardPre image semantic machine limit reserve environment)
    (ip : machine.ip = BitVec.ofNat 16 304) :
    ∃ target, lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Steps 4 machine
        (fullImageGcGuardAfterSkip machine target) ∧
      (fullImageGcGuardAfterSkip machine target).ip =
        BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) ∧
      FullImageGcGuardPre image semantic
        (fullImageGcGuardAfterSkip machine target) limit reserve environment := by
  obtain ⟨target,found,patchStep,callAfterPatch⟩ :=
    pre.toFullImageCallPre.gcPatch_step compiled ip
  obtain ⟨codeTarget,codeFound,baseBound,code⟩ :=
    fullCompile_nativeGcStackGuardCode compiled
  have same : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let afterPatch := fullImageGcPatchAfter machine target
  let afterCmp := fullImageGcGuardAfterCmp machine target
  let afterBranch := fullImageGcGuardAfterBranch machine target
  let afterSkip := fullImageGcGuardAfterSkip machine target
  have prePatch : FullImageGcGuardPre image semantic afterPatch
      limit reserve environment := pre.gcPatch_frame
  have codeSix : (image.code.drop
      (target-image.layout.codeStart)).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] := by
    have selected := congrArg (List.take 6) code
    simpa [List.take_take] using selected
  have codeFour : (image.code.drop
      (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
    have selected := congrArg (List.take 4) code
    simpa [List.take_take] using selected
  have codeSkip : (image.code.drop
      ((target-image.layout.codeStart)+6)).take 3 =
      [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00] := by
    have selected := congrArg (fun bytes => (bytes.drop 6).take 3) code
    simpa [List.drop_take,List.take_take,List.drop_drop,Nat.add_comm] using selected
  have guardLoaded := nativeConsGuardBranchLoaded_of_code
    baseBound codeSix prePatch.toFullImageCallPre.nativeCode
  have landing : afterPatch.ip = BitVec.ofNat 16 target := by
    exact resolvedRuntimePatch_execute_ip machine 304 target (by decide) ip
  have cmpStep : ArchitectureCore.Step afterPatch afterCmp := by
    change ArchitectureCore.Step afterPatch
      (RuntimeCore.execute false nativeConsCmpInstruction 4 afterPatch)
    exact nativeCons_label6_cmp_step
      (nativeGcGuardLoaded_of_code baseBound codeFour
        prePatch.toFullImageCallPre.nativeCode)
      prePatch.toFullImageCallPre.codeSegment landing
  have cmpFrame : EvalReadOnly afterPatch afterCmp := by
    refine ⟨nativeCons_cmp_memory afterPatch,
      nativeCons_cmp_segments afterPatch,nativeCons_cmp_registers afterPatch,
      ?_,?_,?_⟩ <;> rfl
  have preCmp : FullImageGcGuardPre image semantic afterCmp
      limit reserve environment := prePatch.readonly_frame cmpFrame
  have carry : afterCmp.flags.carry = false := by
    change decide ((afterPatch.regs .sp).toNat <
      (loadWord afterPatch .ds (BitVec.ofNat 16 0xfffc)).toNat) = false
    rw [prePatch.boundary_word compiled]
    have floor := prePatch.stack_floor
    simp [show ¬ (afterPatch.regs .sp).toNat < 16416 by omega]
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+4) := by
    simp [afterCmp,fullImageGcGuardAfterCmp,afterPatch,
      nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setFlags,landing,
      BitVec.ofNat_add_ofNat]
  have branchStep : ArchitectureCore.Step afterCmp afterBranch := by
    change ArchitectureCore.Step afterCmp
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 afterCmp)
    exact nativeCons_label6_guardBranch_step
      (nativeConsGuardBranchLoaded_of_code baseBound codeSix
        preCmp.toFullImageCallPre.nativeCode)
      preCmp.toFullImageCallPre.codeSegment ipCmp
  have branchFrame : EvalReadOnly afterCmp afterBranch := by
    have flagsEq : afterBranch.flags = afterCmp.flags := by
      change (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
        afterCmp).flags = afterCmp.flags
      exact nativeCons_guardBranch_flags afterCmp
    refine ⟨nativeCons_guardBranch_memory afterCmp,
      nativeCons_guardBranch_segments afterCmp,
      nativeCons_guardBranch_registers afterCmp,?_,?_,?_⟩
    · exact congrArg Flags.direction flagsEq
    · exact congrArg Flags.interrupt flagsEq
    · exact congrArg Flags.trap flagsEq
  have preBranch : FullImageGcGuardPre image semantic afterBranch
      limit reserve environment := preCmp.readonly_frame branchFrame
  have ipBranch : afterBranch.ip = BitVec.ofNat 16 (target+6) := by
    exact nativeCons_guardBranch_ip_of_not_carry ipCmp carry
  have skipLoaded := nativeConsGuardSkipLoaded_of_code
    baseBound codeSkip preBranch.toFullImageCallPre.nativeCode
  have skipStep : ArchitectureCore.Step afterBranch afterSkip := by
    change ArchitectureCore.Step afterBranch
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 afterBranch)
    exact nativeCons_guardSkip_step skipLoaded
      preBranch.toFullImageCallPre.codeSegment ipBranch
  have skipFrame : EvalReadOnly afterBranch afterSkip := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have preSkip : FullImageGcGuardPre image semantic afterSkip
      limit reserve environment := preBranch.readonly_frame skipFrame
  have ipSkip : afterSkip.ip =
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) :=
    nativeCons_guardSkip_ip ipBranch
  refine ⟨target,found,?_,ipSkip,preSkip⟩
  exact .succ patchStep (.succ cmpStep (.succ branchStep
    (.succ skipStep (.zero _))))

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageGcGuardPre.boundary_word
#print axioms SlispCompiler.Correctness.assemble_nativeGc_stackGuard_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeGcStackGuardCode
#print axioms SlispCompiler.Correctness.FullImageGcGuardPre.gcPatch_guard_success
