import SlispCompiler.Correctness.FullNativeDispatchJump

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The complete five-item assembly head emitted for one dispatch-tree node. -/
def dispatchNodeHead (node : Nat) (left right : List Nat) : List Asm :=
  [.label (50000+node),cmpAx (32768+4*node),
    .branch .equal (1000+node),
    .branch .below (Full.dispatchLabel left),
    .jump (Full.dispatchLabel right)]

/-- Every member of a successfully constructed dispatch tree occurs as the
    pivot of an actual complete five-item node head.  The proof is an
    induction over the construction fuel, not a bounded-depth enumeration. -/
theorem dispatchTree_member_head {fuel : Nat} {nodes : List Nat}
    {items : List Asm} {node : Nat}
    (built : Full.dispatchTree fuel nodes = .ok items)
    (member : node ∈ nodes) :
    ∃ left right before after,
      items = before ++ dispatchNodeHead node left right ++ after := by
  induction fuel generalizing nodes items with
  | zero =>
    simp [Full.dispatchTree] at built
  | succ fuel ih =>
    have positive : 0 < nodes.length := by
      exact List.length_pos_of_mem member
    obtain ⟨pivot,left,right,leftCode,rightCode,_labelEq,leftEq,split,
        leftTree,rightTree,itemsEq⟩ :=
      dispatchTree_head (fuel := fuel) positive (by
        simpa [Nat.succ_eq_add_one] using built)
    have nodesEq : nodes = left ++ pivot::right := by
      calc
        nodes = nodes.take (nodes.length/2) ++
            nodes.drop (nodes.length/2) := (List.take_append_drop _ _).symm
        _ = left ++ pivot::right := by rw [← leftEq,split]
    rw [nodesEq,List.mem_append,List.mem_cons] at member
    rcases member with leftMember | pivotMember | rightMember
    · obtain ⟨childLeft,childRight,before,after,childEq⟩ :=
        ih leftTree leftMember
      refine ⟨childLeft,childRight,
        dispatchNodeHead pivot left right ++ before,
        after ++ rightCode,?_⟩
      rw [itemsEq,childEq]
      simp [dispatchNodeHead,List.append_assoc]
    · subst node
      exact ⟨left,right,[],leftCode ++ rightCode,by
        simpa [dispatchNodeHead,List.append_assoc] using itemsEq⟩
    · obtain ⟨childLeft,childRight,before,after,childEq⟩ :=
        ih rightTree rightMember
      refine ⟨childLeft,childRight,
        dispatchNodeHead pivot left right ++ leftCode ++ before,
        after,?_⟩
      rw [itemsEq,childEq]
      simp [dispatchNodeHead,List.append_assoc]

/-- Every source heap node, at arbitrary balanced-tree depth, occurs as an
    actual dispatch node in the complete native assembly. -/
theorem buildNativeAssembly_dispatchMember_prefix {source : Image}
    {layout : Layout} {items : List Asm} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ left right before after,
      items = before ++ dispatchNodeHead node left right ++ after := by
  obtain ⟨dispatch,body,tree,itemsEq⟩ :=
    buildNativeAssembly_dispatchTree_prefix built
  have member : node ∈ List.range source.initialHeap.size := by
    simp [nodeBound]
  obtain ⟨left,right,before,after,shape⟩ :=
    dispatchTree_member_head tree member
  refine ⟨left,right,
    Full.nativeEntryAssembly source ++ Full.stackGuard ++
      [.jump (Full.dispatchLabel (List.range source.initialHeap.size))] ++ before,
    after ++ body,?_⟩
  rw [itemsEq,shape]
  simp [List.append_assoc]

/-- The assembler resolves every dispatch member label and emits its exact
    median-pointer comparison bytes, uniformly over arbitrary tree depth. -/
theorem assemble_nativeDispatchMember_cmp_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target,
      lookupLabel labels (50000+node) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes (32768+4*node)).map (BitVec.ofNat 8) := by
  obtain ⟨left,right,before,after,shape⟩ :=
    buildNativeAssembly_dispatchMember_prefix nodeBound built
  have literalShape : items = before ++
      .label (50000+node) ::
      .bytes ([0x3d] ++ wordBytes (32768+4*node)) ::
      ([.branch .equal (1000+node),
        .branch .below (Full.dispatchLabel left),
        .jump (Full.dispatchLabel right)] ++ after) := by
    simpa [dispatchNodeHead,cmpAx,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  exact ⟨target,found,bound,by simpa [wordBytes] using code⟩

theorem assemble_nativeDispatchMember_cmp_code {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target,
      lookupLabel labels (50000+node) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 3 =
        (nativeDispatchNodeCmpBytes node).map (BitVec.ofNat 8) := by
  obtain ⟨target,found,bound,code⟩ :=
    assemble_nativeDispatchMember_cmp_bytes nodeBound built assembled
  exact ⟨target,found,bound,by
    simpa [nativeDispatchNodeCmpBytes] using code⟩

/-- Uniform exact bytes for the CMP and equal-routing prefix of every node. -/
theorem assemble_nativeDispatchMember_cmp_equalBranch_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target branchTarget,
      lookupLabel labels (50000+node) = .ok target ∧
      lookupLabel labels (1000+node) = .ok branchTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 5 =
        (([0x3d] ++ wordBytes (32768+4*node)) ++ [0x74,0x03]).map
          (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take 11 =
        (([0x3d] ++ wordBytes (32768+4*node)) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) := by
  obtain ⟨left,right,before,after,shape⟩ :=
    buildNativeAssembly_dispatchMember_prefix nodeBound built
  have literalBranchShape : items = before ++
      .label (50000+node) ::
      .bytes ([0x3d] ++ wordBytes (32768+4*node)) ::
      .branch .equal (1000+node) ::
      ([.branch .below (Full.dispatchLabel left),
        .jump (Full.dispatchLabel right)] ++ after) := by
    simpa [dispatchNodeHead,cmpAx,List.append_assoc] using shape
  obtain ⟨target,branchTarget,found,foundBranch,bound,_position,code,fullCode⟩ :=
    assemble_label_literal_branch_prefix literalBranchShape assembled
  refine ⟨target,branchTarget,found,foundBranch,bound,?_,?_⟩
  · simpa [wordBytes,branchOpcode] using code
  · simpa [wordBytes,branchOpcode] using fullCode

/-- Uniform exact below/otherwise routing bytes for every tree node. -/
theorem assemble_nativeDispatchMember_belowRight_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ left right target leftTarget rightTarget,
      lookupLabel labels (50000+node) = .ok target ∧
      lookupLabel labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel labels (Full.dispatchLabel right) = .ok rightTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+11)).take 11 =
        ([0x72,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes leftTarget (target+19) ++ [0xe9] ++
          relativeBytes rightTarget (target+22)).map (BitVec.ofNat 8) := by
  obtain ⟨left,right,before,after,shape⟩ :=
    buildNativeAssembly_dispatchMember_prefix nodeBound built
  let leftId := Full.dispatchLabel left
  let rightId := Full.dispatchLabel right
  let beforeBlock := before ++
    [.label (50000+node),cmpAx (32768+4*node),
      .branch .equal (1000+node)]
  have blockShape : items = beforeBlock ++
      .branch .below leftId :: .jump rightId :: after := by
    simpa [beforeBlock,leftId,rightId,dispatchNodeHead,List.append_assoc]
      using shape
  obtain ⟨leftTarget,rightTarget,foundLeft,foundRight,blockCode⟩ :=
    assemble_branch_jump_bytes blockShape assembled
  have literalBranchShape : items = before ++
      .label (50000+node) ::
      .bytes ([0x3d] ++ wordBytes (32768+4*node)) ::
      .branch .equal (1000+node) ::
      ([.branch .below leftId,.jump rightId] ++ after) := by
    simpa [dispatchNodeHead,cmpAx,leftId,rightId,List.append_assoc] using shape
  obtain ⟨target,_equalTarget,found,_foundEqual,bound,targetEq,
      _prefix,_full⟩ :=
    assemble_label_literal_branch_prefix literalBranchShape assembled
  have blockOffset : (beforeBlock.map Asm.size).sum =
      (target-layout.codeStart)+11 := by
    simp [beforeBlock,cmpAx,Asm.size,wordBytes]
    omega
  have leftNext : layout.codeStart+(beforeBlock.map Asm.size).sum+8 =
      target+19 := by
    rw [blockOffset]
    omega
  have rightNext : layout.codeStart+(beforeBlock.map Asm.size).sum+11 =
      target+22 := by
    rw [blockOffset]
    omega
  refine ⟨left,right,target,leftTarget,rightTarget,found,foundLeft,foundRight,
    bound,?_⟩
  rw [leftNext,rightNext] at blockCode
  rw [← blockOffset]
  simpa [branchOpcode] using blockCode

/-- One successful assembly supplies the mutually consistent targets and
    exact bytes for the complete routing block of every dispatch member. -/
theorem assemble_nativeDispatchMember_node_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ left right target branchTarget leftTarget rightTarget,
      lookupLabel labels (50000+node) = .ok target ∧
      lookupLabel labels (1000+node) = .ok branchTarget ∧
      lookupLabel labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel labels (Full.dispatchLabel right) = .ok rightTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 11 =
        (([0x3d] ++ wordBytes (32768+4*node)) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) ∧
      (bytes.drop ((target-layout.codeStart)+11)).take 11 =
        ([0x72,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes leftTarget (target+19) ++ [0xe9] ++
          relativeBytes rightTarget (target+22)).map (BitVec.ofNat 8) := by
  obtain ⟨target,branchTarget,found,branchFound,bound,_short,prefixCode⟩ :=
    assemble_nativeDispatchMember_cmp_equalBranch_bytes nodeBound built assembled
  obtain ⟨left,right,routeTarget,leftTarget,rightTarget,routeFound,leftFound,
      rightFound,_routeBound,route⟩ :=
    assemble_nativeDispatchMember_belowRight_bytes nodeBound built assembled
  have same : routeTarget = target := by
    rw [found] at routeFound
    exact (Except.ok.inj routeFound).symm
  subst routeTarget
  exact ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,branchFound,
    leftFound,rightFound,bound,prefixCode,route⟩

theorem assemble_nativeDispatchMember_node_code {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ left right target branchTarget leftTarget rightTarget,
      lookupLabel labels (50000+node) = .ok target ∧
      lookupLabel labels (1000+node) = .ok branchTarget ∧
      lookupLabel labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel labels (Full.dispatchLabel right) = .ok rightTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 11 =
        ((nativeDispatchNodeCmpBytes node) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) ∧
      (bytes.drop ((target-layout.codeStart)+11)).take 11 =
        (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).map
          (BitVec.ofNat 8) := by
  obtain ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,
      branchFound,leftFound,rightFound,bound,prefixCode,route⟩ :=
    assemble_nativeDispatchMember_node_bytes nodeBound built assembled
  exact ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,branchFound,
    leftFound,rightFound,bound,by
      simpa [nativeDispatchNodeCmpBytes] using prefixCode,by
      simpa [nativeDispatchRootBelowRightBytes] using route⟩

/-- Package the pointwise node theorem before entering the compiler's result
    monad.  Keeping the universal quantifier intact prevents later proof
    search from repeatedly instantiating the negation of the existential node
    witnesses. -/
theorem assemble_nativeDispatchAllNode_code {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∀ node, node < source.initialHeap.size →
      ∃ left right target branchTarget leftTarget rightTarget,
        lookupLabel labels (50000+node) = .ok target ∧
        lookupLabel labels (1000+node) = .ok branchTarget ∧
        lookupLabel labels (Full.dispatchLabel left) = .ok leftTarget ∧
        lookupLabel labels (Full.dispatchLabel right) = .ok rightTarget ∧
        layout.codeStart ≤ target ∧
        (bytes.drop (target-layout.codeStart)).take 11 =
          ((nativeDispatchNodeCmpBytes node) ++
            [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
            relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) ∧
        (bytes.drop ((target-layout.codeStart)+11)).take 11 =
          (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).map
            (BitVec.ofNat 8) := by
  intro node nodeBound
  exact assemble_nativeDispatchMember_node_code nodeBound built assembled

/-- Lift the universal node certificate through exactly the two compiler
    stages that create native assembly and resolve its labels. -/
theorem buildNativeAssembly_dispatchAllNode_satisfies
    (source : Image) (layout : Layout) (external : List (Nat × Nat)) :
    ResultSatisfies (Full.buildNativeAssembly source layout) (fun items =>
      ResultSatisfies (assemble layout items external) (fun output =>
        ∀ node, node < source.initialHeap.size →
          ∃ left right target branchTarget leftTarget rightTarget,
            lookupLabel output.2 (50000+node) = .ok target ∧
            lookupLabel output.2 (1000+node) = .ok branchTarget ∧
            lookupLabel output.2 (Full.dispatchLabel left) = .ok leftTarget ∧
            lookupLabel output.2 (Full.dispatchLabel right) = .ok rightTarget ∧
            layout.codeStart ≤ target ∧
            (output.1.drop (target-layout.codeStart)).take 11 =
              ((nativeDispatchNodeCmpBytes node) ++
                [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
                relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) ∧
            (output.1.drop ((target-layout.codeStart)+11)).take 11 =
              (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).map
                (BitVec.ofNat 8))) := by
  rw [resultSatisfies_iff]
  intro items built
  rw [resultSatisfies_iff]
  intro output assembled
  exact assemble_nativeDispatchAllNode_code built assembled

/-- Successful compilation provides exact assembler provenance for the CMP at
    every source-heap dispatch node, not only the root or its two children. -/
def NativeDispatchAllCmpCodeProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ target,
      lookupLabel image.labels (50000+node) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 3 =
        (nativeDispatchNodeCmpBytes node).map (BitVec.ofNat 8)

def NativeDispatchAllNodeCodeProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ left right target branchTarget leftTarget rightTarget,
      lookupLabel image.labels (50000+node) = .ok target ∧
      lookupLabel image.labels (1000+node) = .ok branchTarget ∧
      lookupLabel image.labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel right) = .ok rightTarget ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 11 =
        ((nativeDispatchNodeCmpBytes node) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) ∧
      (image.code.drop ((target-image.layout.codeStart)+11)).take 11 =
        (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).map
          (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchAllCmpCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchAllCmpCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchAllCmpCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeDispatchMember_cmp_code]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchAllNodeCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchAllNodeCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchAllNodeCodeProvenance]
  intro _ _ _ _ _ _ _ _ _ _
  intro items built output assembled
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have certificate := assemble_nativeDispatchAllNode_code
    (layout := {source.layout with codeLimit := 65536})
    (bytes := output.1) (labels := output.2) built assembled
  simpa using certificate

theorem fullCompile_nativeDispatchAllCmpCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeDispatchAllCmpCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchAllCmpCode_satisfies source) compiled

theorem fullCompile_nativeDispatchAllNodeCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeDispatchAllNodeCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchAllNodeCode_satisfies source) compiled

/-- At any depth, a state retaining the actual loader's code bytes and landed
    at a resolved dispatch label takes the compiler-emitted median CMP Step. -/
theorem fullCompile_dispatchMember_cmp_step {text : String} {image : Image}
    {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (loaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    ∃ target,
      lookupLabel image.labels (50000+node) = .ok target ∧
      (machine.ip = BitVec.ofNat 16 target →
        ArchitectureCore.Step machine
          (RuntimeCore.execute false
            (nativeDispatchNodeCmpInstruction node) 3 machine)) := by
  obtain ⟨target,found,bound,code⟩ :=
    fullCompile_nativeDispatchAllCmpCode compiled node nodeBound
  refine ⟨target,found,?_⟩
  intro ip
  exact nativeDispatchNode_cmp_step
    (nativeDispatchNodeCmpLoaded_of_code bound code loaded) cs ip

def nativeDispatchNodePrefixBytes (node target branchTarget : Nat) : List Nat :=
  nativeDispatchNodeCmpBytes node ++ [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes branchTarget (target+11)

def NativeDispatchNodePrefixLoaded (image : Image) (machine : State)
    (node target branchTarget : Nat) : Prop :=
  ∀ i byte,
    ((nativeDispatchNodePrefixBytes node target branchTarget).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

theorem nativeDispatchNodePrefixLoaded_of_code {image : Image}
    {machine : State} {node target branchTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 11 =
      (nativeDispatchNodePrefixBytes node target branchTarget).map
        (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeDispatchNodePrefixLoaded image machine node target branchTarget := by
  intro i byte selected
  have bound : i < 11 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,
      relativeBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

theorem NativeDispatchNodePrefixLoaded.memory_frame {image : Image}
    {before after : State} {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image before node target branchTarget)
    (memory : after.memory = before.memory) :
    NativeDispatchNodePrefixLoaded image after node target branchTarget := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

theorem NativeDispatchNodePrefixLoaded.cmp {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget) :
    NativeDispatchNodeCmpLoaded image machine node target := by
  intro i byte selected
  have bound : i < (nativeDispatchNodeCmpBytes node).length :=
    (List.getElem?_eq_some_iff.mp selected).1
  apply loaded i byte
  rw [nativeDispatchNodePrefixBytes,List.append_assoc,List.map_append,
    List.getElem?_append_left (by simpa using bound)]
  exact selected

def nativeDispatchNodePrefixByte (node target branchTarget index : Nat) : Byte :=
  BitVec.ofNat 8
    ((nativeDispatchNodePrefixBytes node target branchTarget)[index]?.getD 0)

theorem fetch_nativeDispatchNodePrefix_three {image : Image} {machine : State}
    {node target branchTarget offset : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (offsetBound : offset+3 ≤ 11)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+offset)) :
    (fetch machine).take 3 =
      [(nativeDispatchNodePrefixByte node target branchTarget offset).toNat,
       (nativeDispatchNodePrefixByte node target branchTarget (offset+1)).toNat,
       (nativeDispatchNodePrefixByte node target branchTarget (offset+2)).toNat] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+offset) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(offset+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  simp only [Nat.add_zero]
  have selected (i : Nat) (bound : i < 11) :
      ((nativeDispatchNodePrefixBytes node target branchTarget).map
        (BitVec.ofNat 8))[i]? =
          some (nativeDispatchNodePrefixByte node target branchTarget i) := by
    have sourceBound : i <
        (nativeDispatchNodePrefixBytes node target branchTarget).length := by
      simpa [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,
        relativeBytes,wordBytes] using bound
    rw [List.getElem?_map,List.getElem?_eq_getElem sourceBound]
    simp [nativeDispatchNodePrefixByte,List.getElem?_eq_getElem sourceBound]
  rw [loaded offset _ (selected offset (by omega)),
    loaded (offset+1) _ (selected (offset+1) (by omega)),
    loaded (offset+2) _ (selected (offset+2) (by omega))]

theorem fetch_nativeDispatchNodeEqualBranch {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    (fetch machine).take 2 = [0x74,0x03] := by
  have three := fetch_nativeDispatchNodePrefix_three loaded
    (offset := 3) (by omega) cs ip
  have firstTwo := congrArg (List.take 2) three
  simpa [nativeDispatchNodePrefixByte,nativeDispatchNodePrefixBytes,
    nativeDispatchNodeCmpBytes,relativeBytes,wordBytes,List.take_take]
    using firstTwo

theorem fetch_nativeDispatchNodeEqualSkip {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+5)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  have three := fetch_nativeDispatchNodePrefix_three loaded
    (offset := 5) (by omega) cs ip
  simpa [nativeDispatchNodePrefixByte,nativeDispatchNodePrefixBytes,
    nativeDispatchNodeCmpBytes,relativeBytes,wordBytes] using three

theorem fetch_nativeDispatchNodeEqualJump {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+8)) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes branchTarget (target+11) := by
  have three := fetch_nativeDispatchNodePrefix_three loaded
    (offset := 8) (by omega) cs ip
  simp [nativeDispatchNodePrefixByte,nativeDispatchNodePrefixBytes,
    nativeDispatchNodeCmpBytes,relativeBytes,wordBytes,BitVec.toNat_ofNat]
    at three ⊢
  omega

theorem nativeDispatchNode_equalBranch_step {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeDispatchNodeEqualBranch loaded cs ip
  have decoded := nativeDispatchRoot_equalBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualBranchInstruction,2,decoded,
    .base false nativeDispatchRootEqualBranchInstruction 2 machine⟩

theorem nativeDispatchNode_equalSkip_step {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+5)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
        machine) := by
  have fetched := fetch_nativeDispatchNodeEqualSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualSkipInstruction,3,decoded,
    .base false nativeDispatchRootEqualSkipInstruction 3 machine⟩

theorem nativeDispatchNode_equalJump_step {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+8)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootEqualJumpInstruction target branchTarget) 3
        machine) := by
  have fetched := fetch_nativeDispatchNodeEqualJump loaded cs ip
  have decoded := nativeDispatchRoot_equalJump_decode target branchTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeDispatchRootEqualJumpInstruction target branchTarget),3,
    decoded,.base false
      (nativeDispatchRootEqualJumpInstruction target branchTarget) 3 machine⟩

theorem nativeDispatchNode_cmp_ip (node : Nat) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction node) 3
      machine).ip = machine.ip+BitVec.ofNat 16 3 := by rfl

theorem nativeDispatchNode_cmp_memory (node : Nat) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction node) 3
      machine).memory = machine.memory := by rfl

theorem nativeDispatchNode_cmp_segments (node : Nat) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction node) 3
      machine).segments = machine.segments := by rfl

theorem nativeDispatchNode_cmp_zero (node : Nat) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction node) 3
      machine).flags.zero = true ↔
        machine.regs .ax = BitVec.ofNat 16 (32768+4*node) := by
  change ((machine.regs .ax - BitVec.ofNat 16 (32768+4*node)) == 0) = true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have leftBound := (machine.regs .ax).isLt
    have rightBound := (BitVec.ofNat 16 (32768+4*node)).isLt
    simp only [BitVec.toNat_sub,show (0 : Word).toNat=0 from by decide]
      at numeric
    omega
  · intro equal
    rw [equal]
    simp

theorem nativeDispatchNode_cmp_carry (node : Nat) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction node) 3
      machine).flags.carry = true ↔
        (machine.regs .ax).toNat <
          (BitVec.ofNat 16 (32768+4*node)).toNat := by
  change (aluFlags .cmp (machine.regs .ax)
    (BitVec.ofNat 16 (32768+4*node)) machine.flags).carry = true ↔ _
  exact cmp_carry _ _ _

theorem fullCompile_dispatchMember_node_loaded {text : String} {image : Image}
    {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (loaded : CodeBytesLoaded image machine) :
    ∃ left right target branchTarget leftTarget rightTarget,
      lookupLabel image.labels (50000+node) = .ok target ∧
      lookupLabel image.labels (1000+node) = .ok branchTarget ∧
      lookupLabel image.labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel right) = .ok rightTarget ∧
      target+22 ≤ 65536 ∧
      NativeDispatchNodePrefixLoaded image machine node target branchTarget ∧
      NativeDispatchRootBelowRightLoaded image machine
        target leftTarget rightTarget := by
  obtain ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,
      branchFound,leftFound,rightFound,bound,prefixCode,routeCode⟩ :=
    fullCompile_nativeDispatchAllNodeCode compiled node nodeBound
  refine ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,
    branchFound,leftFound,rightFound,?_,?_,?_⟩
  · have codeLength : (target-image.layout.codeStart)+22 ≤ image.code.length := by
      have lengthEq := congrArg List.length routeCode
      simp [nativeDispatchRootBelowRightBytes,relativeBytes,wordBytes]
        at lengthEq
      omega
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  · exact nativeDispatchNodePrefixLoaded_of_code bound (by
      simpa [nativeDispatchNodePrefixBytes] using prefixCode) loaded
  · exact nativeDispatchRootBelowRightLoaded_of_code bound routeCode loaded

def nativeDispatchNodeAfterCmp (node : Nat) (machine : State) : State :=
  RuntimeCore.execute false (nativeDispatchNodeCmpInstruction node) 3 machine

def nativeDispatchNodeAfterEqualBranch (node : Nat) (machine : State) : State :=
  RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
    (nativeDispatchNodeAfterCmp node machine)

def nativeDispatchNodeAfterEqualSkip (node : Nat) (machine : State) : State :=
  RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
    (nativeDispatchNodeAfterEqualBranch node machine)

def nativeDispatchNodeAfterEqualJump (node target branchTarget : Nat)
    (machine : State) : State :=
  RuntimeCore.execute false
    (nativeDispatchRootEqualJumpInstruction target branchTarget) 3
    (nativeDispatchNodeAfterEqualBranch node machine)

def nativeDispatchNodeAfterBelowBranch (node : Nat) (machine : State) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (nativeDispatchNodeAfterEqualSkip node machine)

def nativeDispatchNodeAfterBelowSkip (node : Nat) (machine : State) : State :=
  RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3
    (nativeDispatchNodeAfterBelowBranch node machine)

def nativeDispatchNodeAfterLeftJump (node target leftTarget : Nat)
    (machine : State) : State :=
  RuntimeCore.execute false
    (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3
    (nativeDispatchNodeAfterBelowBranch node machine)

def nativeDispatchNodeAfterRightJump (node target rightTarget : Nat)
    (machine : State) : State :=
  RuntimeCore.execute false
    (nativeDispatchRootRightJumpInstruction target rightTarget) 3
    (nativeDispatchNodeAfterBelowSkip node machine)

/-- One generic loaded node block executes all three routing alternatives.
    This theorem is independent of tree depth; recursive callers reuse it at
    every assembler-resolved child label. -/
theorem nativeDispatchNode_route {image : Image} {machine : State}
    {node target branchTarget leftTarget rightTarget : Nat}
    (prefixLoaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (routeLoaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target)
    (targetBound : target+22 ≤ 65536) :
    ArchitectureCore.Step machine (nativeDispatchNodeAfterCmp node machine) ∧
    ArchitectureCore.Step (nativeDispatchNodeAfterCmp node machine)
      (nativeDispatchNodeAfterEqualBranch node machine) ∧
    (machine.regs .ax = BitVec.ofNat 16 (32768+4*node) →
      ArchitectureCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualJump node target branchTarget machine) ∧
      (nativeDispatchNodeAfterEqualJump node target branchTarget machine).ip =
        BitVec.ofNat 16 branchTarget) ∧
    ((machine.regs .ax).toNat <
        (BitVec.ofNat 16 (32768+4*node)).toNat →
      ArchitectureCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualSkip node machine) ∧
      ArchitectureCore.Step (nativeDispatchNodeAfterEqualSkip node machine)
        (nativeDispatchNodeAfterBelowBranch node machine) ∧
      ArchitectureCore.Step (nativeDispatchNodeAfterBelowBranch node machine)
        (nativeDispatchNodeAfterLeftJump node target leftTarget machine) ∧
      (nativeDispatchNodeAfterLeftJump node target leftTarget machine).ip =
        BitVec.ofNat 16 leftTarget) ∧
    ((BitVec.ofNat 16 (32768+4*node)).toNat <
        (machine.regs .ax).toNat →
      ArchitectureCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualSkip node machine) ∧
      ArchitectureCore.Step (nativeDispatchNodeAfterEqualSkip node machine)
        (nativeDispatchNodeAfterBelowBranch node machine) ∧
      ArchitectureCore.Step (nativeDispatchNodeAfterBelowBranch node machine)
        (nativeDispatchNodeAfterBelowSkip node machine) ∧
      ArchitectureCore.Step (nativeDispatchNodeAfterBelowSkip node machine)
        (nativeDispatchNodeAfterRightJump node target rightTarget machine) ∧
      (nativeDispatchNodeAfterRightJump node target rightTarget machine).ip =
        BitVec.ofNat 16 rightTarget) := by
  have cmpStep : ArchitectureCore.Step machine
      (nativeDispatchNodeAfterCmp node machine) :=
    nativeDispatchNode_cmp_step prefixLoaded.cmp cs ip
  have cmpIp : (nativeDispatchNodeAfterCmp node machine).ip =
      BitVec.ofNat 16 (target+3) := by
    rw [nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_ip,ip]
    simp [BitVec.ofNat_add_ofNat]
  have prefixCmp : NativeDispatchNodePrefixLoaded image
      (nativeDispatchNodeAfterCmp node machine) node target branchTarget :=
    prefixLoaded.memory_frame (nativeDispatchNode_cmp_memory node machine)
  have csCmp : (nativeDispatchNodeAfterCmp node machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_segments]
    exact cs
  have branchStep : ArchitectureCore.Step
      (nativeDispatchNodeAfterCmp node machine)
      (nativeDispatchNodeAfterEqualBranch node machine) := by
    exact nativeDispatchNode_equalBranch_step prefixCmp csCmp cmpIp
  refine ⟨cmpStep,branchStep,?_,?_,?_⟩
  · intro equal
    have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero = true :=
      (nativeDispatchNode_cmp_zero node machine).2 equal
    have branchIp := nativeDispatchRoot_equalBranch_ip_of_zero cmpIp zero
    have prefixBranch : NativeDispatchNodePrefixLoaded image
        (nativeDispatchNodeAfterEqualBranch node machine)
        node target branchTarget := by
      apply prefixCmp.memory_frame
      exact nativeDispatchRoot_equalBranch_memory _
    have csBranch : (nativeDispatchNodeAfterEqualBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_segments]
      exact csCmp
    have jumpStep := nativeDispatchNode_equalJump_step
      prefixBranch csBranch branchIp
    refine ⟨jumpStep,?_⟩
    exact nativeDispatchRoot_equalJump_ip (by omega) branchIp
  · intro less
    have notEqual : machine.regs .ax ≠ BitVec.ofNat 16 (32768+4*node) := by
      intro equal
      rw [equal] at less
      omega
    have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero = false := by
      cases value : (nativeDispatchNodeAfterCmp node machine).flags.zero with
      | false => rfl
      | true => exact False.elim (notEqual
          ((nativeDispatchNode_cmp_zero node machine).1 value))
    have branchIp := nativeDispatchRoot_equalBranch_ip_of_not_zero cmpIp zero
    have prefixBranch := prefixCmp.memory_frame
      (nativeDispatchRoot_equalBranch_memory
        (nativeDispatchNodeAfterCmp node machine))
    have csBranch : (nativeDispatchNodeAfterEqualBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_segments]
      exact csCmp
    have skipStep := nativeDispatchNode_equalSkip_step
      prefixBranch csBranch branchIp
    have skipIp := nativeDispatchRoot_equalSkip_ip branchIp
    have routeSkip : NativeDispatchRootBelowRightLoaded image
        (nativeDispatchNodeAfterEqualSkip node machine)
        target leftTarget rightTarget := by
      apply routeLoaded.memory_frame
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_memory,
        nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
        nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]
    have csSkip : (nativeDispatchNodeAfterEqualSkip node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_segments]
      exact csBranch
    have belowStep := nativeDispatchRoot_belowBranch_step routeSkip csSkip skipIp
    have carry : (nativeDispatchNodeAfterCmp node machine).flags.carry = true :=
      (nativeDispatchNode_cmp_carry node machine).2 less
    have carrySkip : (nativeDispatchNodeAfterEqualSkip node machine).flags.carry =
        true := by
      rw [nativeDispatchNodeAfterEqualSkip]
      change (nativeDispatchNodeAfterEqualBranch node machine).flags.carry = true
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_flags]
      exact carry
    have belowIp := nativeDispatchRoot_belowBranch_ip_of_carry skipIp carrySkip
    have routeBelow := routeSkip.memory_frame
      (nativeCons_guardBranch_memory
        (nativeDispatchNodeAfterEqualSkip node machine))
    have csBelow : (nativeDispatchNodeAfterBelowBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_segments]
      exact csSkip
    have leftStep := nativeDispatchRoot_belowLeftJump_step
      routeBelow csBelow belowIp
    refine ⟨skipStep,belowStep,leftStep,?_⟩
    exact nativeDispatchRoot_belowLeftJump_ip (by omega) belowIp
  · intro greater
    have notEqual : machine.regs .ax ≠ BitVec.ofNat 16 (32768+4*node) := by
      intro equal
      rw [equal] at greater
      omega
    have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero = false := by
      cases value : (nativeDispatchNodeAfterCmp node machine).flags.zero with
      | false => rfl
      | true => exact False.elim (notEqual
          ((nativeDispatchNode_cmp_zero node machine).1 value))
    have branchIp := nativeDispatchRoot_equalBranch_ip_of_not_zero cmpIp zero
    have prefixBranch := prefixCmp.memory_frame
      (nativeDispatchRoot_equalBranch_memory
        (nativeDispatchNodeAfterCmp node machine))
    have csBranch : (nativeDispatchNodeAfterEqualBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_segments]
      exact csCmp
    have skipStep := nativeDispatchNode_equalSkip_step
      prefixBranch csBranch branchIp
    have skipIp := nativeDispatchRoot_equalSkip_ip branchIp
    have routeSkip : NativeDispatchRootBelowRightLoaded image
        (nativeDispatchNodeAfterEqualSkip node machine)
        target leftTarget rightTarget := by
      apply routeLoaded.memory_frame
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_memory,
        nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
        nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]
    have csSkip : (nativeDispatchNodeAfterEqualSkip node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_segments]
      exact csBranch
    have belowStep := nativeDispatchRoot_belowBranch_step routeSkip csSkip skipIp
    have notCarryCmp :
        (nativeDispatchNodeAfterCmp node machine).flags.carry = false := by
      cases carry : (nativeDispatchNodeAfterCmp node machine).flags.carry with
      | false => rfl
      | true =>
        have less := (nativeDispatchNode_cmp_carry node machine).1 carry
        omega
    have notCarrySkip :
        (nativeDispatchNodeAfterEqualSkip node machine).flags.carry = false := by
      rw [nativeDispatchNodeAfterEqualSkip]
      change (nativeDispatchNodeAfterEqualBranch node machine).flags.carry = false
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_flags]
      exact notCarryCmp
    have belowIp :=
      nativeDispatchRoot_belowBranch_ip_of_not_carry skipIp notCarrySkip
    have routeBelow := routeSkip.memory_frame
      (nativeCons_guardBranch_memory
        (nativeDispatchNodeAfterEqualSkip node machine))
    have csBelow : (nativeDispatchNodeAfterBelowBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_segments]
      exact csSkip
    have belowSkipStep := nativeDispatchRoot_belowSkip_step
      routeBelow csBelow belowIp
    have belowSkipIp := nativeDispatchRoot_belowSkip_ip belowIp
    have routeFinal := routeBelow.memory_frame
      (nativeDispatchRoot_belowSkip_memory
        (nativeDispatchNodeAfterBelowBranch node machine))
    have csFinal : (nativeDispatchNodeAfterBelowSkip node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterBelowSkip,
        nativeDispatchRoot_belowSkip_segments]
      exact csBelow
    have rightStep := nativeDispatchRoot_rightJump_step
      routeFinal csFinal belowSkipIp
    refine ⟨skipStep,belowStep,belowSkipStep,rightStep,?_⟩
    exact nativeDispatchRoot_rightJump_ip (by omega) belowSkipIp

theorem nativeDispatchNodeAfterLeftJump_memory (node target leftTarget : Nat)
    (machine : State) :
    (nativeDispatchNodeAfterLeftJump node target leftTarget machine).memory =
      machine.memory := by
  rw [nativeDispatchNodeAfterLeftJump,nativeDispatchRoot_belowLeftJump_memory,
    nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_memory,
    nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_memory,
    nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
    nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]

theorem nativeDispatchNodeAfterRightJump_memory (node target rightTarget : Nat)
    (machine : State) :
    (nativeDispatchNodeAfterRightJump node target rightTarget machine).memory =
      machine.memory := by
  rw [nativeDispatchNodeAfterRightJump,nativeDispatchRoot_rightJump_memory,
    nativeDispatchNodeAfterBelowSkip,nativeDispatchRoot_belowSkip_memory,
    nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_memory,
    nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_memory,
    nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
    nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]

theorem nativeDispatchNodeAfterLeftJump_segments (node target leftTarget : Nat)
    (machine : State) :
    (nativeDispatchNodeAfterLeftJump node target leftTarget machine).segments =
      machine.segments := by
  rw [nativeDispatchNodeAfterLeftJump,nativeDispatchRoot_belowLeftJump_segments,
    nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_segments,
    nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_segments,
    nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_segments,
    nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_segments]

theorem nativeDispatchNodeAfterRightJump_segments (node target rightTarget : Nat)
    (machine : State) :
    (nativeDispatchNodeAfterRightJump node target rightTarget machine).segments =
      machine.segments := by
  rw [nativeDispatchNodeAfterRightJump,nativeDispatchRoot_rightJump_segments,
    nativeDispatchNodeAfterBelowSkip,nativeDispatchRoot_belowSkip_segments,
    nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_segments,
    nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_segments,
    nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_segments,
    nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_segments]

/-- At arbitrary depth, an empty selected child resolves to the compiler's
    common label 5 and the landed state executes the actual loaded TEST. -/
theorem fullCompile_dispatchMember_emptySelected_label5Test
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (loaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : ∀ target, lookupLabel image.labels (50000+node) = .ok target →
      machine.ip = BitVec.ofNat 16 target) :
    ∃ left right target branchTarget leftTarget rightTarget,
      lookupLabel image.labels (50000+node) = .ok target ∧
      lookupLabel image.labels (1000+node) = .ok branchTarget ∧
      lookupLabel image.labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel right) = .ok rightTarget ∧
      (left = [] →
        (machine.regs .ax).toNat <
          (BitVec.ofNat 16 (32768+4*node)).toNat →
        ArchitectureCore.Step
          (nativeDispatchNodeAfterLeftJump node target leftTarget machine)
          (RuntimeCore.execute false nativeLabel5TestInstruction 2
            (nativeDispatchNodeAfterLeftJump node target leftTarget machine))) ∧
      (right = [] →
        (BitVec.ofNat 16 (32768+4*node)).toNat <
          (machine.regs .ax).toNat →
        ArchitectureCore.Step
          (nativeDispatchNodeAfterRightJump node target rightTarget machine)
          (RuntimeCore.execute false nativeLabel5TestInstruction 2
            (nativeDispatchNodeAfterRightJump node target rightTarget machine))) := by
  obtain ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,
      branchFound,leftFound,rightFound,targetBound,prefixLoaded,routeLoaded⟩ :=
    fullCompile_dispatchMember_node_loaded compiled nodeBound loaded
  have routes := nativeDispatchNode_route prefixLoaded routeLoaded cs
    (ip target found) targetBound
  obtain ⟨testTarget,testFound,testBound,testCode⟩ :=
    fullCompile_nativeLabel5TestCode compiled
  have testLoaded : NativeLabel5TestLoaded image machine testTarget :=
    nativeLabel5TestLoaded_of_code testBound (by
      simpa [nativeLabel5TestBytes] using testCode) loaded
  refine ⟨left,right,target,branchTarget,leftTarget,rightTarget,found,
    branchFound,leftFound,rightFound,?_,?_⟩
  · intro leftEmpty less
    have leftIsFive : Full.dispatchLabel left = 5 := by
      rw [leftEmpty]
      rfl
    have targetEq : leftTarget = testTarget := by
      rw [leftIsFive,testFound] at leftFound
      exact (Except.ok.inj leftFound).symm
    subst leftTarget
    have finalLoaded : NativeLabel5TestLoaded image
        (nativeDispatchNodeAfterLeftJump node target testTarget machine)
        testTarget :=
      testLoaded.memory_frame
        (nativeDispatchNodeAfterLeftJump_memory node target testTarget machine)
    have finalCs :
        (nativeDispatchNodeAfterLeftJump node target testTarget machine).segments
          .cs = BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterLeftJump_segments]
      exact cs
    have finalIp := (routes.2.2.2.1 less).2.2.2
    exact nativeLabel5_test_step finalLoaded finalCs finalIp
  · intro rightEmpty greater
    have rightIsFive : Full.dispatchLabel right = 5 := by
      rw [rightEmpty]
      rfl
    have targetEq : rightTarget = testTarget := by
      rw [rightIsFive,testFound] at rightFound
      exact (Except.ok.inj rightFound).symm
    subst rightTarget
    have finalLoaded : NativeLabel5TestLoaded image
        (nativeDispatchNodeAfterRightJump node target testTarget machine)
        testTarget :=
      testLoaded.memory_frame
        (nativeDispatchNodeAfterRightJump_memory node target testTarget machine)
    have finalCs :
        (nativeDispatchNodeAfterRightJump node target testTarget machine).segments
          .cs = BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterRightJump_segments]
      exact cs
    have finalIp := (routes.2.2.2.2 greater).2.2.2.2
    exact nativeLabel5_test_step finalLoaded finalCs finalIp

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.dispatchTree_member_head
#print axioms SlispCompiler.Correctness.buildNativeAssembly_dispatchMember_prefix
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchMember_cmp_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchMember_cmp_code
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchMember_cmp_equalBranch_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchMember_belowRight_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchMember_node_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchMember_node_code
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchAllNode_code
#print axioms SlispCompiler.Correctness.buildNativeAssembly_dispatchAllNode_satisfies
#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchAllCmpCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchAllNodeCode
#print axioms SlispCompiler.Correctness.fullCompile_dispatchMember_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_dispatchMember_node_loaded
#print axioms SlispCompiler.Correctness.nativeDispatchNode_route
#print axioms SlispCompiler.Correctness.fullCompile_dispatchMember_emptySelected_label5Test
