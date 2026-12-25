import SlispCompiler.Correctness.FullImageGcGuardPrecondition

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-- The minimal semantic input missing from the common full-image contract:
    DI names the GC candidate and that candidate belongs to the represented
    heap.  DX continues to be supplied by the inherited environment word. -/
structure FullImageGcDiPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment candidate : Ptr) : Prop extends
    FullImageGcGuardPre image semantic machine limit reserve environment where
  diWord : machine.regs .di = encodePtr candidate
  candidateBound : PtrInHeap semantic.eval.data.next candidate

/-- The existing semantic wrapper projects to the concrete raw304 contract.
This is the forward compatibility half of factoring the route theorem: the
other constructor will project `FullImageGcRecursiveEntry` plus its explicit
owned data/floor resources without inventing a semantic Eval state. -/
theorem FullImageGcDiPre.toFullImageGcRaw304Pre {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (ip : machine.ip = BitVec.ofNat 16 304) :
    FullImageGcRaw304Pre image machine (encodePtr candidate)
      (encodePtr environment) :=
  ⟨pre.toFullImageGcGuardPre.toFullImageCallPre.nativeCode,
    pre.toFullImageGcGuardPre.toFullImageCallPre.runtimeWrites,
    pre.toFullImageGcGuardPre.dataBytes,
    pre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment,
    pre.toFullImageGcGuardPre.toFullImageCallPre.dataSegment,
    ip,pre.toFullImageGcGuardPre.stack_floor,pre.diWord,
    pre.toFullImageGcGuardPre.toFullImageCallPre.environmentWord⟩

def NativeGcDiCodeProvenance (image : Image) : Prop :=
  ∃ target oldTarget,
    lookupLabel image.labels 7 = .ok target ∧
    lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop ((target-image.layout.codeStart)+12)).take 4 =
      [0x39,0xd7,0x72,0x03].map (BitVec.ofNat 8)

/-- Successful assembly locates the actual `CMP DI,DX; JB raw249` block
    exactly twelve bytes after native label 7. -/
theorem assemble_nativeGc_diCmpBranch_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target oldTarget,
      lookupLabel labels 7 = .ok target ∧
      lookupLabel labels (Full.rawLabel 249) = .ok oldTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+12)).take 4 =
        [0x39,0xd7,0x72,0x03].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_gcWrapperHead built
  have labelShape : items = before ++ .label 7 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 ::
      ([aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308)] ++ after) := by
    simpa [nativeGcWrapperHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,stackFound,baseBound,position,
    guardSix,guardTwelve⟩ :=
      assemble_label_literal_branch_prefix labelShape assembled
  let beforeCmp := before ++ [.label 7] ++ Full.stackGuard
  have cmpShape : items = beforeCmp ++
      .bytes [0x39,0xd7] :: .branch .below (Full.rawLabel 249) ::
      .jump (Full.rawLabel 308) :: after := by
    simpa [beforeCmp,nativeGcWrapperHead,Full.stackGuard,aluReg,
      registerCode,List.append_assoc] using shape
  obtain ⟨cmpStart,oldTarget,oldFound,cmpPosition,four,ten⟩ :=
    assemble_literal_branch_prefix cmpShape assembled
  have cmpStartEq : cmpStart = target+12 := by
    rw [cmpPosition,position]
    simp [beforeCmp,Full.stackGuard,Asm.size]
    omega
  have offsetEq : cmpStart-layout.codeStart =
      (target-layout.codeStart)+12 := by omega
  refine ⟨target,oldTarget,found,oldFound,baseBound,?_⟩
  rw [← offsetEq]
  simpa [branchOpcode] using four

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGcDiCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGcDiCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGcDiCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGc_diCmpBranch_bytes]

theorem fullCompile_nativeGcDiCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeGcDiCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGcDiCode_satisfies source) compiled

def NativeGcDiCmpBranchLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    [BitVec.ofNat 8 0x39,BitVec.ofNat 8 0xd7,
      BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03][i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+12+i))) = byte

theorem nativeGcDiCmpBranchLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop
      ((target-image.layout.codeStart)+12)).take 4 =
      [BitVec.ofNat 8 0x39,BitVec.ofNat 8 0xd7,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03])
    (loaded : CodeBytesLoaded image machine) :
    NativeGcDiCmpBranchLoaded image machine target := by
  intro i byte selected
  have bound : i < 4 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded
    ((target-image.layout.codeStart)+12+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+12+i) = target+12+i := by omega
  simpa [address] using memoryByte

def nativeGcDiCmpInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.alu .cmp (.reg .di) (.reg .dx))))

theorem nativeGc_diCmp_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x39,0xd7] ++ suffix) =
      some (.base nativeGcDiCmpInstruction,2) := by rfl

theorem fetch_nativeGc_diCmp {image : Image} {machine : State} {target : Nat}
    (loaded : NativeGcDiCmpBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    (fetch machine).take 2 = [0x39,0xd7] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+12) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+12+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1]
  have b0 := loaded 0 (BitVec.ofNat 8 0x39) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0xd7) (by rfl)
  simp [b0,b1]

theorem nativeGc_diCmp_step {image : Image} {machine : State} {target : Nat}
    (loaded : NativeGcDiCmpBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeGcDiCmpInstruction 2 machine) := by
  have fetched := fetch_nativeGc_diCmp loaded cs ip
  have decoded := nativeGc_diCmp_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeGcDiCmpInstruction,2,decoded,
    .base false nativeGcDiCmpInstruction 2 machine⟩

theorem fetch_nativeGc_diBranch {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeGcDiCmpBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+14)) :
    (fetch machine).take 2 = [0x72,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+14) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+12+(2+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  have b0 := loaded 2 (BitVec.ofNat 8 0x72) (by rfl)
  have b1 := loaded 3 (BitVec.ofNat 8 0x03) (by rfl)
  simp [b0,b1]

theorem nativeGc_diBranch_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeGcDiCmpBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+14)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine) := by
  have fetched := fetch_nativeGc_diBranch loaded cs ip
  have decoded := nativeCons_label6_guardBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsGuardBranchInstruction,2,decoded,
    .base false nativeConsGuardBranchInstruction 2 machine⟩

def fullImageGcDiAfterCmp (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeGcDiCmpInstruction 2
    (fullImageGcGuardAfterSkip machine target)

def fullImageGcDiAfterBranch (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (fullImageGcDiAfterCmp machine target)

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

/-- The concrete six-step raw304-to-DI-branch prefix factors through the
instruction-level contract.  The branch decision is stated over the two
machine words, so both semantic Eval callers and recursive GC entries can use
the same trace theorem. -/
theorem FullImageGcRaw304Pre.gc_di_route_prefix
    {text : String} {image : Image} {machine : State}
    {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord) :
    ∃ target oldTarget, lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      ArchitectureCore.Steps 6 machine
        (fullImageGcDiAfterBranch machine target) ∧
      ((candidateWord.toNat < thresholdWord.toNat →
          (fullImageGcDiAfterBranch machine target).ip =
            BitVec.ofNat 16 (target+19)) ∧
        (¬ candidateWord.toNat < thresholdWord.toNat →
          (fullImageGcDiAfterBranch machine target).ip =
            BitVec.ofNat 16 (target+16))) := by
  obtain ⟨target,found,guardSteps,guardIp⟩ :=
    pre.gcPatch_guard_success compiled
  obtain ⟨codeTarget,oldTarget,codeFound,oldFound,baseBound,code⟩ :=
    fullCompile_nativeGcDiCode compiled
  have same : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let afterGuard := fullImageGcGuardAfterSkip machine target
  let afterCmp := fullImageGcDiAfterCmp machine target
  let afterBranch := fullImageGcDiAfterBranch machine target
  have guardCode : CodeBytesLoaded image afterGuard := by
    intro i byte selected
    change afterGuard.memory _ = byte
    rw [show afterGuard.memory = machine.memory by
      dsimp only [afterGuard,fullImageGcGuardAfterSkip,fullImageGcGuardAfterBranch,
        fullImageGcGuardAfterCmp]
      rw [nativeCons_guardSkip_memory,nativeCons_guardBranch_memory,
        nativeCons_cmp_memory]
      rfl]
    exact pre.nativeCode i byte selected
  have guardCs : afterGuard.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterGuard.segments .cs = _
    rw [show afterGuard.segments = machine.segments by
      dsimp only [afterGuard,fullImageGcGuardAfterSkip,fullImageGcGuardAfterBranch,
        fullImageGcGuardAfterCmp]
      rw [nativeCons_guardSkip_segments,nativeCons_guardBranch_segments,
        nativeCons_cmp_segments]
      rfl]
    exact pre.codeSegment
  have loaded := nativeGcDiCmpBranchLoaded_of_code baseBound code guardCode
  have cmpStep : ArchitectureCore.Step afterGuard afterCmp :=
    nativeGc_diCmp_step loaded guardCs guardIp
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+14) := by
    change afterGuard.ip + BitVec.ofNat 16 2 = _
    rw [guardIp,BitVec.ofNat_add_ofNat]
    apply congrArg
    simp [Full.stackGuard,Asm.size]
  have branchLoaded : NativeGcDiCmpBranchLoaded image afterCmp target := by
    intro i byte selected
    change afterCmp.memory _ = byte
    rw [show afterCmp.memory = afterGuard.memory by rfl]
    exact loaded i byte selected
  have csCmp : afterCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterCmp.segments .cs = _
    rw [show afterCmp.segments = afterGuard.segments by rfl]
    exact guardCs
  have branchStep : ArchitectureCore.Step afterCmp afterBranch :=
    nativeGc_diBranch_step branchLoaded csCmp ipCmp
  have sixSteps : ArchitectureCore.Steps 6 machine afterBranch := by
    exact architectureSteps_append guardSteps
      (.succ cmpStep (.succ branchStep (.zero _)))
  have registers : afterGuard.regs = machine.regs := by
    change (fullImageGcGuardAfterSkip machine target).regs = machine.regs
    unfold fullImageGcGuardAfterSkip fullImageGcGuardAfterBranch
      fullImageGcGuardAfterCmp
    rw [nativeCons_guardSkip_registers,nativeCons_guardBranch_registers,
      nativeCons_cmp_registers]
    rfl
  have di : afterGuard.regs .di = candidateWord :=
    (congrFun registers .di).trans pre.candidate
  have dx : afterGuard.regs .dx = thresholdWord :=
    (congrFun registers .dx).trans pre.threshold
  have carry : afterCmp.flags.carry =
      decide (candidateWord.toNat < thresholdWord.toNat) := by
    change decide ((afterGuard.regs .di).toNat <
      (afterGuard.regs .dx).toNat) = _
    rw [di,dx]
  refine ⟨target,oldTarget,found,oldFound,sixSteps,?_,?_⟩
  · intro old
    have carryTrue : afterCmp.flags.carry = true := by
      rw [carry]
      simp [old]
    change (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
      afterCmp).ip = _
    rw [nativeCons_guardBranch_ip,carryTrue]
    change afterCmp.ip + BitVec.ofNat 16 2 + BitVec.ofNat 16 3 = _
    rw [ipCmp,BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
  · intro fresh
    have carryFalse : afterCmp.flags.carry = false := by
      rw [carry]
      simp [fresh]
    change (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
      afterCmp).ip = _
    rw [nativeCons_guardBranch_ip,carryFalse]
    change afterCmp.ip + BitVec.ofNat 16 2 = _
    rw [ipCmp,BitVec.ofNat_add_ofNat]

/-- The actual label-7 DI comparison and conditional branch execute after the
    accepted four-step guard path.  The semantic word-order premise chooses
    either the raw249 relocation site or the raw308 skip site. -/
theorem FullImageGcDiPre.gc_di_route_prefix {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (ip : machine.ip = BitVec.ofNat 16 304) :
    ∃ target oldTarget, lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      ArchitectureCore.Steps 6 machine
        (fullImageGcDiAfterBranch machine target) ∧
      (((encodePtr candidate).toNat < (encodePtr environment).toNat →
          (fullImageGcDiAfterBranch machine target).ip =
            BitVec.ofNat 16 (target+19)) ∧
        (¬ (encodePtr candidate).toNat < (encodePtr environment).toNat →
          (fullImageGcDiAfterBranch machine target).ip =
            BitVec.ofNat 16 (target+16))) := by
  exact (pre.toFullImageGcRaw304Pre ip).gc_di_route_prefix compiled
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.assemble_nativeGc_diCmpBranch_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeGcDiCode
#print axioms SlispCompiler.Correctness.nativeGc_diCmp_step
#print axioms SlispCompiler.Correctness.FullImageGcDiPre.gc_di_route_prefix
