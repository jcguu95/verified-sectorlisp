import SlispCompiler.Correctness.FullImageGcDiEntry

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def nativeGcRouteBytes (target oldTarget freshTarget : Nat) : List Nat :=
  [0x72,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes oldTarget (target+22) ++
    [0xe9] ++ relativeBytes freshTarget (target+25)

def NativeGcRelocationCodeProvenance (image : Image) : Prop :=
  ∃ target oldTarget freshTarget,
    lookupLabel image.labels 7 = .ok target ∧
    lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
    lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop ((target-image.layout.codeStart)+14)).take 11 =
      (nativeGcRouteBytes target oldTarget freshTarget).map (BitVec.ofNat 8)

/-- The full conditional relocation and following unconditional jump are the
    actual assembler output.  Both destinations come from the successful
    label table, not from assumed runtime offsets. -/
theorem assemble_nativeGc_relocation_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target oldTarget freshTarget,
      lookupLabel labels 7 = .ok target ∧
      lookupLabel labels (Full.rawLabel 249) = .ok oldTarget ∧
      lookupLabel labels (Full.rawLabel 308) = .ok freshTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+14)).take 11 =
        (nativeGcRouteBytes target oldTarget freshTarget).map
          (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_gcWrapperHead built
  have labelShape : items = before ++ .label 7 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 ::
      ([aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308)] ++ after) := by
    simpa [nativeGcWrapperHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,stackFound,baseBound,position,
    guardSix,guardTwelve⟩ :=
      assemble_label_literal_branch_prefix labelShape assembled
  let beforeBranch := before ++ [.label 7] ++ Full.stackGuard ++
    [aluReg .cmp .di .dx]
  have routeShape : items = beforeBranch ++
      .branch .below (Full.rawLabel 249) ::
      .jump (Full.rawLabel 308) :: after := by
    simpa [beforeBranch,nativeGcWrapperHead,List.append_assoc] using shape
  obtain ⟨oldTarget,freshTarget,oldFound,freshFound,route⟩ :=
    assemble_branch_jump_bytes routeShape assembled
  have offset : (beforeBranch.map Asm.size).sum =
      (target-layout.codeStart)+14 := by
    rw [position]
    simp [beforeBranch,Full.stackGuard,Asm.size,aluReg,registerCode]
  have oldBase : layout.codeStart+
      (beforeBranch.map Asm.size).sum+8 = target+22 := by
    rw [offset]
    omega
  have freshBase : layout.codeStart+
      (beforeBranch.map Asm.size).sum+11 = target+25 := by
    rw [offset]
    omega
  rw [oldBase,freshBase] at route
  refine ⟨target,oldTarget,freshTarget,found,oldFound,freshFound,
    baseBound,?_⟩
  rw [← offset]
  simpa [nativeGcRouteBytes,branchOpcode,Nat.add_assoc] using route

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGcRelocationCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeGcRelocationCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGcRelocationCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGc_relocation_bytes]

theorem fullCompile_nativeGcRelocationCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeGcRelocationCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGcRelocationCode_satisfies source) compiled

def NativeGcRelativeJumpLoaded (image : Image) (machine : State)
    (site target : Nat) : Prop :=
  ∀ i byte,
    (([0xe9] ++ relativeBytes target (site+3)).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (site+i))) = byte

theorem nativeGcRelativeJumpLoaded_of_code {image : Image} {machine : State}
    {site target : Nat}
    (baseBound : image.layout.codeStart ≤ site)
    (code : (image.code.drop
      (site-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes target (site+3)).map (BitVec.ofNat 8)))
    (loaded : CodeBytesLoaded image machine) :
    NativeGcRelativeJumpLoaded image machine site target := by
  intro i byte selected
  have bound : i < 3 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [relativeBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded (site-image.layout.codeStart+i) byte same
  have address : image.layout.codeStart+
      (site-image.layout.codeStart+i) = site+i := by omega
  simpa [address] using memoryByte

def nativeGcRelativeJumpInstruction (site target : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (target+65536-(site+3)))

def nativeGcRelativeJumpByte (site target index : Nat) : Byte :=
  BitVec.ofNat 8
    (([0xe9] ++ relativeBytes target (site+3))[index]?.getD 0)

theorem fetch_nativeGc_relativeJump {image : Image} {machine : State}
    {site target : Nat}
    (loaded : NativeGcRelativeJumpLoaded image machine site target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 site) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes target (site+3) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 site + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (site+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1,address 2]
  have selected (i : Nat) (bound : i < 3) :
      (([0xe9] ++ relativeBytes target (site+3)).map
        (BitVec.ofNat 8))[i]? =
          some (nativeGcRelativeJumpByte site target i) := by
    have sourceBound : i <
        ([0xe9] ++ relativeBytes target (site+3)).length := by
      simpa [relativeBytes,wordBytes] using bound
    rw [List.getElem?_map,List.getElem?_eq_getElem sourceBound]
    simp only [Option.map_some,nativeGcRelativeJumpByte]
    rw [List.getElem?_eq_getElem sourceBound]
    rfl
  rw [loaded 0 _ (selected 0 (by omega)),
    loaded 1 _ (selected 1 (by omega)),
    loaded 2 _ (selected 2 (by omega))]
  simp [nativeGcRelativeJumpByte,relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeGc_relativeJump_step {image : Image} {machine : State}
    {site target : Nat}
    (loaded : NativeGcRelativeJumpLoaded image machine site target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 site) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeGcRelativeJumpInstruction site target) 3 machine) := by
  have fetched := fetch_nativeGc_relativeJump loaded cs ip
  have decoded := resolvedRuntimePatch_prefix_decode site target
    ((fetch machine).drop 3)
  have decoded' : ArchitectureCore.decode
      (([0xe9] ++ relativeBytes target (site+3)) ++
        (fetch machine).drop 3) =
      some (.base (nativeGcRelativeJumpInstruction site target),3) := by
    simpa [nativeGcRelativeJumpInstruction,Nat.add_assoc] using decoded
  rw [← fetched,List.take_append_drop] at decoded'
  exact ⟨.base (nativeGcRelativeJumpInstruction site target),3,decoded',
    .base false (nativeGcRelativeJumpInstruction site target) 3 machine⟩

theorem FullImageGcDiPre.readonly_frame {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before after : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (pre : FullImageGcDiPre image semantic before limit reserve
      environment candidate)
    (frame : EvalReadOnly before after) :
    FullImageGcDiPre image semantic after limit reserve
      environment candidate :=
  ⟨pre.toFullImageGcGuardPre.readonly_frame frame,
    (congrFun frame.registers .di).trans pre.diWord,pre.candidateBound⟩

private theorem architectureSteps_append {m n : Nat}
    {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

private theorem gcDiPre_after_route_prefix {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (ip : machine.ip = BitVec.ofNat 16 304)
    (found : lookupLabel image.labels 7 = .ok target) :
    FullImageGcDiPre image semantic
      (fullImageGcDiAfterBranch machine target) limit reserve
      environment candidate := by
  obtain ⟨guardTarget,guardFound,guardSteps,guardIp,guardPre⟩ :=
    pre.toFullImageGcGuardPre.gcPatch_guard_success compiled ip
  have same : guardTarget = target := by
    rw [found] at guardFound
    exact (Except.ok.inj guardFound).symm
  subst guardTarget
  let afterGuard := fullImageGcGuardAfterSkip machine target
  let afterCmp := fullImageGcDiAfterCmp machine target
  let afterBranch := fullImageGcDiAfterBranch machine target
  have registers : afterGuard.regs = machine.regs := by
    change (fullImageGcGuardAfterSkip machine target).regs = machine.regs
    unfold fullImageGcGuardAfterSkip fullImageGcGuardAfterBranch
      fullImageGcGuardAfterCmp
    rw [nativeCons_guardSkip_registers,nativeCons_guardBranch_registers,
      nativeCons_cmp_registers]
    rfl
  have atGuard : FullImageGcDiPre image semantic afterGuard limit reserve
      environment candidate :=
    ⟨guardPre,(congrFun registers .di).trans pre.diWord,
      pre.candidateBound⟩
  have cmpFrame : EvalReadOnly afterGuard afterCmp := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have atCmp := atGuard.readonly_frame cmpFrame
  have branchFlags : afterBranch.flags = afterCmp.flags := by
    change (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
      afterCmp).flags = afterCmp.flags
    exact nativeCons_guardBranch_flags afterCmp
  have branchFrame : EvalReadOnly afterCmp afterBranch :=
    ⟨nativeCons_guardBranch_memory afterCmp,
      nativeCons_guardBranch_segments afterCmp,
      nativeCons_guardBranch_registers afterCmp,
      congrArg Flags.direction branchFlags,
      congrArg Flags.interrupt branchFlags,
      congrArg Flags.trap branchFlags⟩
  exact atCmp.readonly_frame branchFrame

def fullImageGcOldRouteAfter (machine : State) (target oldTarget : Nat) : State :=
  RuntimeCore.execute false
    (nativeGcRelativeJumpInstruction (target+19) oldTarget) 3
    (fullImageGcDiAfterBranch machine target)

def fullImageGcFreshSkipAfter (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false
    (nativeGcRelativeJumpInstruction (target+16) (target+22)) 3
    (fullImageGcDiAfterBranch machine target)

def fullImageGcFreshRouteAfter (machine : State) (target freshTarget : Nat) :
    State :=
  RuntimeCore.execute false
    (nativeGcRelativeJumpInstruction (target+22) freshTarget) 3
    (fullImageGcFreshSkipAfter machine target)

/-- The complete raw304 guard and DI branch preserve the executable-memory
view in either branch. Conditional steps use their proved frames. -/
theorem fullImageGcDiAfterBranch_memory (machine : State) (target : Nat) :
    (fullImageGcDiAfterBranch machine target).memory = machine.memory := by
  unfold fullImageGcDiAfterBranch
  rw [nativeCons_guardBranch_memory]
  change (fullImageGcGuardAfterSkip machine target).memory = _
  unfold fullImageGcGuardAfterSkip fullImageGcGuardAfterBranch
    fullImageGcGuardAfterCmp
  rw [nativeCons_guardSkip_memory,nativeCons_guardBranch_memory,
    nativeCons_cmp_memory]
  rfl

theorem fullImageGcDiAfterBranch_segments (machine : State) (target : Nat) :
    (fullImageGcDiAfterBranch machine target).segments = machine.segments := by
  unfold fullImageGcDiAfterBranch
  rw [nativeCons_guardBranch_segments]
  change (fullImageGcGuardAfterSkip machine target).segments = _
  unfold fullImageGcGuardAfterSkip fullImageGcGuardAfterBranch
    fullImageGcGuardAfterCmp
  rw [nativeCons_guardSkip_segments,nativeCons_guardBranch_segments,
    nativeCons_cmp_segments]
  rfl

/-- The old-cell relocation is a seventh concrete step after the common
raw304 prefix.  Its proof uses only compiler-native bytes and the preserved CS;
it does not require a semantic Eval wrapper. -/
theorem FullImageGcRaw304Pre.gc_old_relocation
    {text : String} {image : Image} {machine : State}
    {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord)
    (old : candidateWord.toNat < thresholdWord.toNat) :
    ∃ target oldTarget, lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      ArchitectureCore.Steps 7 machine
        (fullImageGcOldRouteAfter machine target oldTarget) ∧
      (fullImageGcOldRouteAfter machine target oldTarget).ip =
        BitVec.ofNat 16 oldTarget := by
  obtain ⟨target,oldTarget,found,oldFound,sixSteps,oldIp,_⟩ :=
    pre.gc_di_route_prefix compiled
  obtain ⟨codeTarget,codeOld,freshTarget,codeFound,codeOldFound,
    freshFound,baseBound,routeCode⟩ :=
      fullCompile_nativeGcRelocationCode compiled
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have oldEq : codeOld = oldTarget := by
    rw [oldFound] at codeOldFound
    exact (Except.ok.inj codeOldFound).symm
  subst codeOld
  let atBranch := fullImageGcDiAfterBranch machine target
  have siteIp : atBranch.ip = BitVec.ofNat 16 (target+19) := oldIp old
  have oldOffset : target+19-image.layout.codeStart =
      (target-image.layout.codeStart)+19 := by omega
  have oldCode : (image.code.drop
      (target+19-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes oldTarget (target+22)).map
        (BitVec.ofNat 8)) := by
    have selected := congrArg (fun bytes => (bytes.drop 5).take 3) routeCode
    rw [oldOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes]
      using selected
  have atBranchCode : CodeBytesLoaded image atBranch := by
    intro i byte selected
    change atBranch.memory _ = byte
    rw [show atBranch.memory = machine.memory by
      exact fullImageGcDiAfterBranch_memory machine target]
    exact pre.nativeCode i byte selected
  have atBranchCs : atBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change atBranch.segments .cs = _
    rw [show atBranch.segments = machine.segments by
      exact fullImageGcDiAfterBranch_segments machine target]
    exact pre.codeSegment
  have oldLoaded := nativeGcRelativeJumpLoaded_of_code
    (image := image) (site := target+19) (target := oldTarget)
    (by omega) oldCode atBranchCode
  have jumpStep : ArchitectureCore.Step atBranch
      (fullImageGcOldRouteAfter machine target oldTarget) :=
    nativeGc_relativeJump_step oldLoaded atBranchCs siteIp
  have targetBound : target+22 ≤ 65536 := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have landed : (fullImageGcOldRouteAfter machine target oldTarget).ip =
      BitVec.ofNat 16 oldTarget :=
    resolvedRuntimePatch_execute_ip atBranch (target+19) oldTarget
      targetBound siteIp
  exact ⟨target,oldTarget,found,oldFound,
    architectureSteps_append sixSteps (.succ jumpStep (.zero _)),landed⟩

/-- The fresh-cell arm executes the fixed skip and the relocated raw308 jump
from the same instruction-level contract. -/
theorem FullImageGcRaw304Pre.gc_fresh_relocation
    {text : String} {image : Image} {machine : State}
    {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord)
    (fresh : ¬ candidateWord.toNat < thresholdWord.toNat) :
    ∃ target freshTarget, lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
      ArchitectureCore.Steps 8 machine
        (fullImageGcFreshRouteAfter machine target freshTarget) ∧
      (fullImageGcFreshRouteAfter machine target freshTarget).ip =
        BitVec.ofNat 16 freshTarget := by
  obtain ⟨target,oldTarget,found,oldFound,sixSteps,_,freshIp⟩ :=
    pre.gc_di_route_prefix compiled
  obtain ⟨codeTarget,codeOld,freshTarget,codeFound,codeOldFound,
    freshFound,baseBound,routeCode⟩ :=
      fullCompile_nativeGcRelocationCode compiled
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let atBranch := fullImageGcDiAfterBranch machine target
  let afterSkip := fullImageGcFreshSkipAfter machine target
  have branchIp : atBranch.ip = BitVec.ofNat 16 (target+16) := freshIp fresh
  have skipOffset : target+16-image.layout.codeStart =
      (target-image.layout.codeStart)+16 := by omega
  have freshOffset : target+22-image.layout.codeStart =
      (target-image.layout.codeStart)+22 := by omega
  have skipCode : (image.code.drop
      (target+16-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes (target+22) (target+19)).map
        (BitVec.ofNat 8)) := by
    have selected := congrArg (fun bytes => (bytes.drop 2).take 3) routeCode
    rw [skipOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes]
      using selected
  have freshCode : (image.code.drop
      (target+22-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes freshTarget (target+25)).map
        (BitVec.ofNat 8)) := by
    have selected := congrArg (fun bytes => (bytes.drop 8).take 3) routeCode
    rw [freshOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes]
      using selected
  have atBranchCode : CodeBytesLoaded image atBranch := by
    intro i byte selected
    change atBranch.memory _ = byte
    rw [show atBranch.memory = machine.memory by
      exact fullImageGcDiAfterBranch_memory machine target]
    exact pre.nativeCode i byte selected
  have atBranchCs : atBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change atBranch.segments .cs = _
    rw [show atBranch.segments = machine.segments by
      exact fullImageGcDiAfterBranch_segments machine target]
    exact pre.codeSegment
  have skipLoaded := nativeGcRelativeJumpLoaded_of_code
    (image := image) (site := target+16) (target := target+22)
    (by omega) skipCode atBranchCode
  have skipStep : ArchitectureCore.Step atBranch afterSkip :=
    nativeGc_relativeJump_step skipLoaded atBranchCs branchIp
  have skipBound : target+19 ≤ 65536 := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have skipIp : afterSkip.ip = BitVec.ofNat 16 (target+22) :=
    resolvedRuntimePatch_execute_ip atBranch (target+16) (target+22)
      skipBound branchIp
  have afterSkipCode : CodeBytesLoaded image afterSkip := by
    intro i byte selected
    change afterSkip.memory _ = byte
    rw [show afterSkip.memory = machine.memory by
      change atBranch.memory = machine.memory
      exact fullImageGcDiAfterBranch_memory machine target]
    exact pre.nativeCode i byte selected
  have afterSkipCs : afterSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterSkip.segments .cs = _
    rw [show afterSkip.segments = machine.segments by
      change atBranch.segments = machine.segments
      exact fullImageGcDiAfterBranch_segments machine target]
    exact pre.codeSegment
  have freshLoaded := nativeGcRelativeJumpLoaded_of_code
    (image := image) (site := target+22) (target := freshTarget)
    (by omega) freshCode afterSkipCode
  have freshStep : ArchitectureCore.Step afterSkip
      (fullImageGcFreshRouteAfter machine target freshTarget) :=
    nativeGc_relativeJump_step freshLoaded afterSkipCs skipIp
  have freshBound : target+25 ≤ 65536 := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have landed : (fullImageGcFreshRouteAfter machine target freshTarget).ip =
      BitVec.ofNat 16 freshTarget :=
    resolvedRuntimePatch_execute_ip afterSkip (target+22) freshTarget
      freshBound skipIp
  exact ⟨target,freshTarget,found,freshFound,
    architectureSteps_append sixSteps
      (.succ skipStep (.succ freshStep (.zero _))),landed⟩

/-- The semantic-old branch executes its assembler-relocated E9 and lands at
    the resolved raw249 target.  No claim is made about execution there. -/
theorem FullImageGcDiPre.gc_old_relocation {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (ip : machine.ip = BitVec.ofNat 16 304)
    (old : (encodePtr candidate).toNat < (encodePtr environment).toNat) :
    ∃ target oldTarget, lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      ArchitectureCore.Steps 7 machine
        (fullImageGcOldRouteAfter machine target oldTarget) ∧
      (fullImageGcOldRouteAfter machine target oldTarget).ip =
        BitVec.ofNat 16 oldTarget ∧
      FullImageGcDiPre image semantic
        (fullImageGcOldRouteAfter machine target oldTarget)
        limit reserve environment candidate := by
  obtain ⟨target,oldTarget,found,oldFound,sixSteps,oldIp,freshIp⟩ :=
    pre.gc_di_route_prefix compiled ip
  obtain ⟨codeTarget,codeOld,freshTarget,codeFound,codeOldFound,
    freshFound,baseBound,routeCode⟩ :=
      fullCompile_nativeGcRelocationCode compiled
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have oldEq : codeOld = oldTarget := by
    rw [oldFound] at codeOldFound
    exact (Except.ok.inj codeOldFound).symm
  subst codeOld
  let atBranch := fullImageGcDiAfterBranch machine target
  have siteIp : atBranch.ip = BitVec.ofNat 16 (target+19) := oldIp old
  have oldOffset : target+19-image.layout.codeStart =
      (target-image.layout.codeStart)+19 := by omega
  have oldCode : (image.code.drop
      (target+19-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes oldTarget (target+22)).map
        (BitVec.ofNat 8)) := by
    have selected := congrArg (fun bytes => (bytes.drop 5).take 3) routeCode
    rw [oldOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes]
      using selected
  have atBranchPre := gcDiPre_after_route_prefix compiled pre ip found
  have oldLoaded := nativeGcRelativeJumpLoaded_of_code
    (image := image) (site := target+19) (target := oldTarget)
    (by omega) oldCode
    atBranchPre.toFullImageGcGuardPre.toFullImageCallPre.nativeCode
  have jumpStep : ArchitectureCore.Step atBranch
      (fullImageGcOldRouteAfter machine target oldTarget) :=
    nativeGc_relativeJump_step oldLoaded
      atBranchPre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment siteIp
  have targetBound : target+22 ≤ 65536 := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have landed : (fullImageGcOldRouteAfter machine target oldTarget).ip =
      BitVec.ofNat 16 oldTarget :=
    resolvedRuntimePatch_execute_ip atBranch (target+19) oldTarget
      targetBound siteIp
  have jumpFrame : EvalReadOnly atBranch
      (fullImageGcOldRouteAfter machine target oldTarget) := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨target,oldTarget,found,oldFound,
    architectureSteps_append sixSteps (.succ jumpStep (.zero _)),
    landed,atBranchPre.readonly_frame jumpFrame⟩

/-- The semantic-fresh branch executes the fixed E9+3 skip and then the
    assembler-relocated raw308 E9, landing at its resolved target. -/
theorem FullImageGcDiPre.gc_fresh_relocation {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (ip : machine.ip = BitVec.ofNat 16 304)
    (fresh : ¬ (encodePtr candidate).toNat <
      (encodePtr environment).toNat) :
    ∃ target freshTarget, lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
      ArchitectureCore.Steps 8 machine
        (fullImageGcFreshRouteAfter machine target freshTarget) ∧
      (fullImageGcFreshRouteAfter machine target freshTarget).ip =
        BitVec.ofNat 16 freshTarget ∧
      FullImageGcDiPre image semantic
        (fullImageGcFreshRouteAfter machine target freshTarget)
        limit reserve environment candidate := by
  obtain ⟨target,oldTarget,found,oldFound,sixSteps,oldIp,freshIp⟩ :=
    pre.gc_di_route_prefix compiled ip
  obtain ⟨codeTarget,codeOld,freshTarget,codeFound,codeOldFound,
    freshFound,baseBound,routeCode⟩ :=
      fullCompile_nativeGcRelocationCode compiled
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let atBranch := fullImageGcDiAfterBranch machine target
  let afterSkip := fullImageGcFreshSkipAfter machine target
  have branchIp : atBranch.ip = BitVec.ofNat 16 (target+16) := freshIp fresh
  have skipOffset : target+16-image.layout.codeStart =
      (target-image.layout.codeStart)+16 := by omega
  have freshOffset : target+22-image.layout.codeStart =
      (target-image.layout.codeStart)+22 := by omega
  have skipCode : (image.code.drop
      (target+16-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes (target+22) (target+19)).map
        (BitVec.ofNat 8)) := by
    have selected := congrArg (fun bytes => (bytes.drop 2).take 3) routeCode
    rw [skipOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes]
      using selected
  have freshCode : (image.code.drop
      (target+22-image.layout.codeStart)).take 3 =
      (([0xe9] ++ relativeBytes freshTarget (target+25)).map
        (BitVec.ofNat 8)) := by
    have selected := congrArg (fun bytes => (bytes.drop 8).take 3) routeCode
    rw [freshOffset]
    simpa [nativeGcRouteBytes,List.drop_take,List.drop_drop,List.take_take,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,relativeBytes,wordBytes]
      using selected
  have atBranchPre := gcDiPre_after_route_prefix compiled pre ip found
  have skipLoaded := nativeGcRelativeJumpLoaded_of_code
    (image := image) (site := target+16) (target := target+22)
    (by omega) skipCode
    atBranchPre.toFullImageGcGuardPre.toFullImageCallPre.nativeCode
  have skipStep : ArchitectureCore.Step atBranch afterSkip :=
    nativeGc_relativeJump_step skipLoaded
      atBranchPre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment branchIp
  have skipBound : target+19 ≤ 65536 := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have skipIp : afterSkip.ip = BitVec.ofNat 16 (target+22) :=
    resolvedRuntimePatch_execute_ip atBranch (target+16) (target+22)
      skipBound branchIp
  have skipFrame : EvalReadOnly atBranch afterSkip := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have afterSkipPre := atBranchPre.readonly_frame skipFrame
  have freshLoaded := nativeGcRelativeJumpLoaded_of_code
    (image := image) (site := target+22) (target := freshTarget)
    (by omega) freshCode
    afterSkipPre.toFullImageGcGuardPre.toFullImageCallPre.nativeCode
  have freshStep : ArchitectureCore.Step afterSkip
      (fullImageGcFreshRouteAfter machine target freshTarget) :=
    nativeGc_relativeJump_step freshLoaded
      afterSkipPre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment skipIp
  have freshBound : target+25 ≤ 65536 := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeGcRouteBytes,relativeBytes,wordBytes] at lengthEq
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have landed : (fullImageGcFreshRouteAfter machine target freshTarget).ip =
      BitVec.ofNat 16 freshTarget :=
    resolvedRuntimePatch_execute_ip afterSkip (target+22) freshTarget
      freshBound skipIp
  have freshFrame : EvalReadOnly afterSkip
      (fullImageGcFreshRouteAfter machine target freshTarget) := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨target,freshTarget,found,freshFound,
    architectureSteps_append sixSteps
      (.succ skipStep (.succ freshStep (.zero _))),landed,
    afterSkipPre.readonly_frame freshFrame⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.assemble_nativeGc_relocation_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeGcRelocationCode
#print axioms SlispCompiler.Correctness.nativeGc_relativeJump_step
#print axioms SlispCompiler.Correctness.FullImageGcDiPre.gc_old_relocation
#print axioms SlispCompiler.Correctness.FullImageGcDiPre.gc_fresh_relocation

#print axioms SlispCompiler.Correctness.fullImageGcDiAfterBranch_memory
#print axioms SlispCompiler.Correctness.fullImageGcDiAfterBranch_segments
