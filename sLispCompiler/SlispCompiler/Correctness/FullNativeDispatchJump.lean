import SlispCompiler.Correctness.FullStackGuardNoCarry
import SlispCompiler.Correctness.RemainingRuntimePatches

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Every nonempty recursive dispatch construction exposes its actual median
    node and the two recursive construction results.  This is the induction
    interface used below; it does not assume that the node list is a range. -/
theorem dispatchTree_head {fuel : Nat} {nodes : List Nat} {items : List Asm}
    (positive : 0 < nodes.length)
    (built : Full.dispatchTree (fuel+1) nodes = .ok items) :
    ∃ pivot left right leftCode rightCode,
      Full.dispatchLabel nodes = 50000+pivot ∧
      left = nodes.take (nodes.length/2) ∧
      nodes.drop (nodes.length/2) = pivot::right ∧
      Full.dispatchTree fuel left = .ok leftCode ∧
      Full.dispatchTree fuel right = .ok rightCode ∧
      items =
        [.label (50000+pivot),cmpAx (32768+4*pivot),
          .branch .equal (1000+pivot),
          .branch .below (Full.dispatchLabel left),
          .jump (Full.dispatchLabel right)] ++ leftCode ++ rightCode := by
  have middleBound : nodes.length/2 < nodes.length := by omega
  have split := List.drop_eq_getElem_cons middleBound
  have selected := List.getElem?_eq_getElem middleBound
  have labelEq : Full.dispatchLabel nodes = 50000+nodes[nodes.length/2] := by
    unfold Full.dispatchLabel
    rw [selected]
  unfold Full.dispatchTree at built
  have nodesNe : nodes ≠ [] := by
    intro empty
    rw [empty] at positive
    simp at positive
  simp only [nodesNe] at built
  rw [split] at built
  simp only at built
  cases leftResult : Full.dispatchTree fuel
      (nodes.take (nodes.length/2)) with
  | error failure => rw [leftResult] at built; contradiction
  | ok leftCode =>
    rw [leftResult] at built
    cases rightResult : Full.dispatchTree fuel
        (nodes.drop (nodes.length/2+1)) with
    | error failure => rw [rightResult] at built; contradiction
    | ok rightCode =>
      rw [rightResult] at built
      injection built with equal
      refine ⟨nodes[nodes.length/2],nodes.take (nodes.length/2),
        nodes.drop (nodes.length/2+1),leftCode,rightCode,labelEq,rfl,split,?_⟩
      exact ⟨leftResult,rightResult,equal.symm⟩

def nativeDispatchJumpBytes (image : Image) (target : Nat) : List Nat :=
  [0xe9] ++ relativeBytes target (image.entry+28)

def nativeDispatchJumpByte (image : Image) (target index : Nat) : Byte :=
  BitVec.ofNat 8 ((nativeDispatchJumpBytes image target)[index]?.getD 0)

def NativeDispatchJumpLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ index, index < 3 →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.entry+25+index))) =
        nativeDispatchJumpByte image target index

/-- The root of a nonempty balanced dispatch tree is not inferred from a
    sample image: it is the constructor's actual median node and its three-way
    comparison prefix. -/
theorem dispatchTree_range_head {count : Nat} {items : List Asm}
    (positive : 0 < count)
    (built : Full.dispatchTree (count+1) (List.range count) = .ok items) :
    ∃ leftCode rightCode,
      Full.dispatchTree count (List.range count |>.take (count/2)) =
        .ok leftCode ∧
      Full.dispatchTree count (List.range count |>.drop (count/2+1)) =
        .ok rightCode ∧
      items =
        [.label (50000+count/2),cmpAx (32768+4*(count/2)),
          .branch .equal (1000+count/2),
          .branch .below (Full.dispatchLabel
            (List.range count |>.take (count/2))),
          .jump (Full.dispatchLabel
            (List.range count |>.drop (count/2+1)))] ++
          leftCode ++ rightCode := by
  have middleBound : count/2 < (List.range count).length := by
    simp
    omega
  have split := List.drop_eq_getElem_cons middleBound
  have pivot : (List.range count)[count/2] = count/2 := by simp
  rw [pivot] at split
  rw [show count+1 = Nat.succ count by omega] at built
  unfold Full.dispatchTree at built
  have rangeNe : List.range count ≠ [] := by
    intro empty
    have lengthEq := congrArg List.length empty
    simp at lengthEq
    omega
  simp only [rangeNe,List.length_range] at built
  rw [split] at built
  simp only at built
  cases leftResult : Full.dispatchTree count
      (List.range count |>.take (count/2)) with
  | error failure => rw [leftResult] at built; contradiction
  | ok leftCode =>
    rw [leftResult] at built
    cases rightResult : Full.dispatchTree count
        (List.range count |>.drop (count/2+1)) with
    | error failure => rw [rightResult] at built; contradiction
    | ok rightCode =>
      rw [rightResult] at built
      injection built with equal
      exact ⟨leftCode,rightCode,rfl,rfl,equal.symm⟩

theorem dispatchLabel_range_of_positive {count : Nat} (positive : 0 < count) :
    Full.dispatchLabel (List.range count) = 50000+count/2 := by
  have bound : count/2 < (List.range count).length := by
    simp
    omega
  have selected := List.getElem?_eq_getElem bound
  have value : (List.range count)[count/2]? = some (count/2) := by
    rw [selected]
    simp
  unfold Full.dispatchLabel
  simp only [List.length_range]
  rw [value]

/-- In every successful nonempty source build, the resolved dispatcher label
    is followed by the median pointer comparison and all three generated
    branch alternatives in the actual complete assembly. -/
theorem buildNativeAssembly_dispatchRoot_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (positive : 0 < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after,
      items = before ++
        [.label (50000+source.initialHeap.size/2),
          cmpAx (32768+4*(source.initialHeap.size/2)),
          .branch .equal (1000+source.initialHeap.size/2),
          .branch .below (Full.dispatchLabel
            (List.range source.initialHeap.size |>.take
              (source.initialHeap.size/2))),
          .jump (Full.dispatchLabel
            (List.range source.initialHeap.size |>.drop
              (source.initialHeap.size/2+1)))] ++ after := by
  obtain ⟨dispatch,body,tree,itemsEq⟩ :=
    buildNativeAssembly_dispatchTree_prefix built
  obtain ⟨leftCode,rightCode,_left,_right,dispatchEq⟩ :=
    dispatchTree_range_head positive tree
  subst dispatch
  let before := Full.nativeEntryAssembly source ++ Full.stackGuard ++
    [.jump (Full.dispatchLabel (List.range source.initialHeap.size))]
  refine ⟨before,leftCode ++ rightCode ++ body,?_⟩
  rw [itemsEq]
  simp [before,List.append_assoc]

/-- If the median root has a nonempty left subtree, the complete native
    assembly contains that subtree's real first node.  The child's label is
    identified through `dispatchLabel`, not guessed from a sample tree. -/
theorem buildNativeAssembly_dispatchLeftChild_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (positive : 0 < source.initialHeap.size)
    (leftPositive : 0 < source.initialHeap.size/2)
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ pivot left right before after,
      Full.dispatchLabel
        (List.range source.initialHeap.size |>.take
          (source.initialHeap.size/2)) = 50000+pivot ∧
      items = before ++
        [.label (50000+pivot),cmpAx (32768+4*pivot),
          .branch .equal (1000+pivot),
          .branch .below (Full.dispatchLabel left),
          .jump (Full.dispatchLabel right)] ++ after := by
  obtain ⟨dispatch,body,tree,itemsEq⟩ :=
    buildNativeAssembly_dispatchTree_prefix built
  obtain ⟨leftCode,rightCode,leftTree,_rightTree,dispatchEq⟩ :=
    dispatchTree_range_head positive tree
  let leftNodes := List.range source.initialHeap.size |>.take
    (source.initialHeap.size/2)
  have leftLength : leftNodes.length = source.initialHeap.size/2 := by
    simp [leftNodes]
    omega
  have leftTree' : Full.dispatchTree
      ((source.initialHeap.size-1)+1) leftNodes = .ok leftCode := by
    rw [show (source.initialHeap.size-1)+1 = source.initialHeap.size by omega]
    simpa [leftNodes] using leftTree
  obtain ⟨pivot,left,right,leftTail,rightTail,labelEq,leftEq,_split,
      _leftTree,_rightTree,leftCodeEq⟩ :=
    dispatchTree_head (nodes := leftNodes) (items := leftCode) (by
      simpa [leftLength] using leftPositive) leftTree'
  let rootHead : List Asm :=
    [.label (50000+source.initialHeap.size/2),
      cmpAx (32768+4*(source.initialHeap.size/2)),
      .branch .equal (1000+source.initialHeap.size/2),
      .branch .below (Full.dispatchLabel leftNodes),
      .jump (Full.dispatchLabel
        (List.range source.initialHeap.size |>.drop
          (source.initialHeap.size/2+1)))]
  let childHead : List Asm :=
    [.label (50000+pivot),cmpAx (32768+4*pivot),
      .branch .equal (1000+pivot),
      .branch .below (Full.dispatchLabel left),
      .jump (Full.dispatchLabel right)]
  refine ⟨pivot,left,right,
    Full.nativeEntryAssembly source ++ Full.stackGuard ++
      [.jump (Full.dispatchLabel (List.range source.initialHeap.size))] ++ rootHead,
    leftTail ++ rightTail ++ rightCode ++ body,labelEq,?_⟩
  rw [itemsEq,dispatchEq,leftCodeEq]
  simp [leftNodes,rootHead,childHead,List.append_assoc]

/-- Symmetric structural exposure of the root's nonempty right subtree. -/
theorem buildNativeAssembly_dispatchRightChild_prefix {source : Image}
    {layout : Layout} {items : List Asm}
    (positive : 0 < source.initialHeap.size)
    (rightPositive : 0 < (List.range source.initialHeap.size |>.drop
      (source.initialHeap.size/2+1)).length)
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ pivot left right before after,
      Full.dispatchLabel
        (List.range source.initialHeap.size |>.drop
          (source.initialHeap.size/2+1)) = 50000+pivot ∧
      items = before ++
        [.label (50000+pivot),cmpAx (32768+4*pivot),
          .branch .equal (1000+pivot),
          .branch .below (Full.dispatchLabel left),
          .jump (Full.dispatchLabel right)] ++ after := by
  obtain ⟨dispatch,body,tree,itemsEq⟩ :=
    buildNativeAssembly_dispatchTree_prefix built
  obtain ⟨leftCode,rightCode,_leftTree,rightTree,dispatchEq⟩ :=
    dispatchTree_range_head positive tree
  let rightNodes := List.range source.initialHeap.size |>.drop
    (source.initialHeap.size/2+1)
  have rightTree' : Full.dispatchTree
      ((source.initialHeap.size-1)+1) rightNodes = .ok rightCode := by
    rw [show (source.initialHeap.size-1)+1 = source.initialHeap.size by omega]
    simpa [rightNodes] using rightTree
  obtain ⟨pivot,left,right,leftTail,rightTail,labelEq,_leftEq,_split,
      _leftTree,_rightTree,rightCodeEq⟩ :=
    dispatchTree_head (nodes := rightNodes) (items := rightCode) (by
      simpa [rightNodes] using rightPositive) rightTree'
  let rootHead : List Asm :=
    [.label (50000+source.initialHeap.size/2),
      cmpAx (32768+4*(source.initialHeap.size/2)),
      .branch .equal (1000+source.initialHeap.size/2),
      .branch .below (Full.dispatchLabel
        (List.range source.initialHeap.size |>.take
          (source.initialHeap.size/2))),
      .jump (Full.dispatchLabel rightNodes)]
  refine ⟨pivot,left,right,
    Full.nativeEntryAssembly source ++ Full.stackGuard ++
      [.jump (Full.dispatchLabel (List.range source.initialHeap.size))] ++
      rootHead ++ leftCode,
    leftTail ++ rightTail ++ body,labelEq,?_⟩
  rw [itemsEq,dispatchEq,rightCodeEq]
  simp [rightNodes,rootHead,List.append_assoc]

def nativeLabel5Head : List Asm :=
  [.label 5,testReg .ax,.branch .equal (Full.rawLabel 468),
    .branch .notSign (Full.rawLabel 374),.jump (Full.rawLabel 415)]

theorem buildNativeAssembly_label5_prefix {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeLabel5Head ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    obtain ⟨before,after,bodyEq⟩ :=
      buildNativeAssemblyBody_label5_prefix bodyResult
    refine ⟨Full.nativeEntryAssembly source ++ before,after,?_⟩
    rw [← itemsEq,bodyEq]
    simp [nativeLabel5Head,List.append_assoc]

/-- The common empty-dispatch target is resolved by the actual assembler and
    begins with the compiler's `TEST AX, AX` bytes. -/
theorem assemble_nativeLabel5_test_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target,
      lookupLabel labels 5 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 2 =
        [0x85,0xc0].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_label5_prefix built
  have literalShape : items = before ++
      .label 5 :: .bytes [0x85,0xc0] ::
      ([.branch .equal (Full.rawLabel 468),
        .branch .notSign (Full.rawLabel 374),
        .jump (Full.rawLabel 415)] ++ after) := by
    simpa [nativeLabel5Head,testReg,registerCode,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  exact ⟨target,found,bound,code⟩

/-- The complete common evaluator prefix is emitted as two adjacent relocated
    blocks.  The first contains `TEST` and the equal branch; the second contains
    the not-sign branch and the final jump into runtime offset 415. -/
theorem assemble_nativeLabel5_route_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target equalTarget notSignTarget jumpTarget,
      lookupLabel labels 5 = .ok target ∧
      lookupLabel labels (Full.rawLabel 468) = .ok equalTarget ∧
      lookupLabel labels (Full.rawLabel 374) = .ok notSignTarget ∧
      lookupLabel labels (Full.rawLabel 415) = .ok jumpTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 10 =
        ([0x85,0xc0,0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes equalTarget (target+10)).map (BitVec.ofNat 8) ∧
      (bytes.drop ((target-layout.codeStart)+10)).take 11 =
        ([0x79,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes notSignTarget (target+18) ++ [0xe9] ++
          relativeBytes jumpTarget (target+21)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_label5_prefix built
  have firstShape : items = before ++
      .label 5 :: .bytes [0x85,0xc0] ::
      .branch .equal (Full.rawLabel 468) ::
      ([.branch .notSign (Full.rawLabel 374),
        .jump (Full.rawLabel 415)] ++ after) := by
    simpa [nativeLabel5Head,testReg,registerCode,List.append_assoc] using shape
  obtain ⟨target,equalTarget,found,equalFound,bound,targetEq,
      _short,firstCode⟩ :=
    assemble_label_literal_branch_prefix firstShape assembled
  let beforeSecond := before ++
    [.label 5,.bytes [0x85,0xc0],.branch .equal (Full.rawLabel 468)]
  have secondShape : items = beforeSecond ++
      .branch .notSign (Full.rawLabel 374) ::
      .jump (Full.rawLabel 415) :: after := by
    simpa [beforeSecond,nativeLabel5Head,testReg,registerCode,
      List.append_assoc] using shape
  obtain ⟨notSignTarget,jumpTarget,notSignFound,jumpFound,secondCode⟩ :=
    assemble_branch_jump_bytes secondShape assembled
  have secondOffset : (beforeSecond.map Asm.size).sum =
      (target-layout.codeStart)+10 := by
    simp [beforeSecond,Asm.size]
    omega
  have notSignNext : layout.codeStart+(beforeSecond.map Asm.size).sum+8 =
      target+18 := by rw [secondOffset]; omega
  have jumpNext : layout.codeStart+(beforeSecond.map Asm.size).sum+11 =
      target+21 := by rw [secondOffset]; omega
  rw [notSignNext,jumpNext,secondOffset] at secondCode
  refine ⟨target,equalTarget,notSignTarget,jumpTarget,found,equalFound,
    notSignFound,jumpFound,bound,?_,?_⟩
  · simpa [branchOpcode] using firstCode
  · simpa [branchOpcode] using secondCode

/-- In the full compiler's fixed external relocation table, raw label 415
    resolves to runtime offset 415 itself. -/
theorem assemble_rawLabel415 {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset))) = .ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 415) = .ok 415 := by
  apply assemble_external_lookup (assembled := assembled)
  rfl

theorem assemble_nativeDispatchLeftChild_cmp_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (positive : 0 < source.initialHeap.size)
    (leftPositive : 0 < source.initialHeap.size/2)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ pivot target,
      Full.dispatchLabel
        (List.range source.initialHeap.size |>.take
          (source.initialHeap.size/2)) = 50000+pivot ∧
      lookupLabel labels (50000+pivot) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes (32768+4*pivot)).map (BitVec.ofNat 8) := by
  obtain ⟨pivot,left,right,before,after,labelEq,shape⟩ :=
    buildNativeAssembly_dispatchLeftChild_prefix positive leftPositive built
  have literalShape : items = before ++
      .label (50000+pivot) ::
      .bytes ([0x3d] ++ wordBytes (32768+4*pivot)) ::
      ([.branch .equal (1000+pivot),
        .branch .below (Full.dispatchLabel left),
        .jump (Full.dispatchLabel right)] ++ after) := by
    simpa [cmpAx,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  exact ⟨pivot,target,labelEq,found,bound,by
    simpa [wordBytes] using code⟩

theorem assemble_nativeDispatchRightChild_cmp_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (positive : 0 < source.initialHeap.size)
    (rightPositive : 0 < (List.range source.initialHeap.size |>.drop
      (source.initialHeap.size/2+1)).length)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ pivot target,
      Full.dispatchLabel
        (List.range source.initialHeap.size |>.drop
          (source.initialHeap.size/2+1)) = 50000+pivot ∧
      lookupLabel labels (50000+pivot) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes (32768+4*pivot)).map (BitVec.ofNat 8) := by
  obtain ⟨pivot,left,right,before,after,labelEq,shape⟩ :=
    buildNativeAssembly_dispatchRightChild_prefix positive rightPositive built
  have literalShape : items = before ++
      .label (50000+pivot) ::
      .bytes ([0x3d] ++ wordBytes (32768+4*pivot)) ::
      ([.branch .equal (1000+pivot),
        .branch .below (Full.dispatchLabel left),
        .jump (Full.dispatchLabel right)] ++ after) := by
    simpa [cmpAx,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  exact ⟨pivot,target,labelEq,found,bound,by
    simpa [wordBytes] using code⟩

/-- The assembler resolves the nonempty dispatch root and emits the exact
    `CMP AX, median-pointer` bytes at that resolved address. -/
theorem assemble_nativeDispatchRoot_cmp_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (positive : 0 < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target,
      lookupLabel labels (50000+source.initialHeap.size/2) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes
          (32768+4*(source.initialHeap.size/2))).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_dispatchRoot_prefix positive built
  have literalShape : items = before ++
      .label (50000+source.initialHeap.size/2) ::
      .bytes ([0x3d] ++ wordBytes
        (32768+4*(source.initialHeap.size/2))) ::
      ([.branch .equal (1000+source.initialHeap.size/2),
        .branch .below (Full.dispatchLabel
          (List.range source.initialHeap.size |>.take
            (source.initialHeap.size/2))),
        .jump (Full.dispatchLabel
          (List.range source.initialHeap.size |>.drop
            (source.initialHeap.size/2+1)))] ++ after) := by
    simpa [cmpAx,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  refine ⟨target,found,bound,?_⟩
  simpa [wordBytes] using code

/-- The root comparison is immediately followed by the assembler's actual
    short equal-branch prefix.  Both labels are obtained from the same
    successful relocation, rather than reconstructed from a sample image. -/
theorem assemble_nativeDispatchRoot_cmp_equalBranch_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (positive : 0 < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target branchTarget,
      lookupLabel labels (50000+source.initialHeap.size/2) = .ok target ∧
      lookupLabel labels (1000+source.initialHeap.size/2) = .ok branchTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 5 =
        (([0x3d] ++ wordBytes
          (32768+4*(source.initialHeap.size/2))) ++ [0x74,0x03]).map
            (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take 11 =
        (([0x3d] ++ wordBytes
          (32768+4*(source.initialHeap.size/2))) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_dispatchRoot_prefix positive built
  have literalBranchShape : items = before ++
      .label (50000+source.initialHeap.size/2) ::
      .bytes ([0x3d] ++ wordBytes
        (32768+4*(source.initialHeap.size/2))) ::
      .branch .equal (1000+source.initialHeap.size/2) ::
      ([.branch .below (Full.dispatchLabel
          (List.range source.initialHeap.size |>.take
            (source.initialHeap.size/2))),
        .jump (Full.dispatchLabel
          (List.range source.initialHeap.size |>.drop
            (source.initialHeap.size/2+1)))] ++ after) := by
    simpa [cmpAx,List.append_assoc] using shape
  obtain ⟨target,branchTarget,found,foundBranch,bound,_position,code,fullCode⟩ :=
    assemble_label_literal_branch_prefix literalBranchShape assembled
  refine ⟨target,branchTarget,found,foundBranch,bound,?_,?_⟩
  · simpa [wordBytes,branchOpcode] using code
  · simpa [wordBytes,branchOpcode] using fullCode

/-- Immediately after the equal-routing expansion, the root emits the complete
    below/otherwise routing block.  Its left and right targets are both tied to
    the successful relocation table. -/
theorem assemble_nativeDispatchRoot_belowRight_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (positive : 0 < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target leftTarget rightTarget,
      lookupLabel labels (50000+source.initialHeap.size/2) = .ok target ∧
      lookupLabel labels (Full.dispatchLabel
        (List.range source.initialHeap.size |>.take
          (source.initialHeap.size/2))) = .ok leftTarget ∧
      lookupLabel labels (Full.dispatchLabel
        (List.range source.initialHeap.size |>.drop
          (source.initialHeap.size/2+1))) = .ok rightTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+11)).take 11 =
        ([0x72,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes leftTarget (target+19) ++ [0xe9] ++
          relativeBytes rightTarget (target+22)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_dispatchRoot_prefix positive built
  let leftId := Full.dispatchLabel
    (List.range source.initialHeap.size |>.take (source.initialHeap.size/2))
  let rightId := Full.dispatchLabel
    (List.range source.initialHeap.size |>.drop
      (source.initialHeap.size/2+1))
  let beforeBlock := before ++
    [.label (50000+source.initialHeap.size/2),
      cmpAx (32768+4*(source.initialHeap.size/2)),
      .branch .equal (1000+source.initialHeap.size/2)]
  have blockShape : items = beforeBlock ++
      .branch .below leftId :: .jump rightId :: after := by
    simpa [beforeBlock,leftId,rightId,List.append_assoc] using shape
  obtain ⟨leftTarget,rightTarget,foundLeft,foundRight,blockCode⟩ :=
    assemble_branch_jump_bytes blockShape assembled
  have literalBranchShape : items = before ++
      .label (50000+source.initialHeap.size/2) ::
      .bytes ([0x3d] ++ wordBytes
        (32768+4*(source.initialHeap.size/2))) ::
      .branch .equal (1000+source.initialHeap.size/2) ::
      ([.branch .below leftId,.jump rightId] ++ after) := by
    simpa [cmpAx,leftId,rightId,List.append_assoc] using shape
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
  refine ⟨target,leftTarget,rightTarget,found,foundLeft,foundRight,bound,?_⟩
  rw [leftNext,rightNext] at blockCode
  rw [← blockOffset]
  simpa [branchOpcode] using blockCode

def NativeLabel5TestCodeProvenance (image : Image) : Prop :=
  ∃ target,
    lookupLabel image.labels 5 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 2 =
      [0x85,0xc0].map (BitVec.ofNat 8)

def NativeLabel5RouteCodeProvenance (image : Image) : Prop :=
  ∃ target equalTarget notSignTarget,
    lookupLabel image.labels 5 = .ok target ∧
    lookupLabel image.labels (Full.rawLabel 468) = .ok equalTarget ∧
    lookupLabel image.labels (Full.rawLabel 374) = .ok notSignTarget ∧
    lookupLabel image.labels (Full.rawLabel 415) = .ok 415 ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 10 =
      ([0x85,0xc0,0x74,0x03,0xe9,0x03,0x00,0xe9] ++
        relativeBytes equalTarget (target+10)).map (BitVec.ofNat 8) ∧
    (image.code.drop ((target-image.layout.codeStart)+10)).take 11 =
      ([0x79,0x03,0xe9,0x03,0x00,0xe9] ++
        relativeBytes notSignTarget (target+18) ++ [0xe9] ++
        relativeBytes 415 (target+21)).map (BitVec.ofNat 8)

def NativeDispatchRootCmpCodeProvenance (image : Image) : Prop :=
  0 < image.initialHeap.size →
    ∃ target,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes
          (32768+4*(image.initialHeap.size/2))).map (BitVec.ofNat 8)

def NativeDispatchRootCmpEqualBranchCodeProvenance (image : Image) : Prop :=
  0 < image.initialHeap.size →
    ∃ target branchTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels (1000+image.initialHeap.size/2) =
        .ok branchTarget ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 5 =
        (([0x3d] ++ wordBytes
          (32768+4*(image.initialHeap.size/2))) ++ [0x74,0x03]).map
            (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart)).take 11 =
        (([0x3d] ++ wordBytes
          (32768+4*(image.initialHeap.size/2))) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8)

def NativeDispatchRootBelowRightCodeProvenance (image : Image) : Prop :=
  0 < image.initialHeap.size →
    ∃ target leftTarget rightTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels (Full.dispatchLabel
        (List.range image.initialHeap.size |>.take
          (image.initialHeap.size/2))) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel
        (List.range image.initialHeap.size |>.drop
          (image.initialHeap.size/2+1))) = .ok rightTarget ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop ((target-image.layout.codeStart)+11)).take 11 =
        ([0x72,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes leftTarget (target+19) ++ [0xe9] ++
          relativeBytes rightTarget (target+22)).map (BitVec.ofNat 8)

def NativeDispatchLeftChildCmpCodeProvenance (image : Image) : Prop :=
  0 < image.initialHeap.size → 0 < image.initialHeap.size/2 →
    ∃ pivot target,
      Full.dispatchLabel
        (List.range image.initialHeap.size |>.take
          (image.initialHeap.size/2)) = 50000+pivot ∧
      lookupLabel image.labels (50000+pivot) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes (32768+4*pivot)).map (BitVec.ofNat 8)

def NativeDispatchRightChildCmpCodeProvenance (image : Image) : Prop :=
  0 < image.initialHeap.size →
    0 < (List.range image.initialHeap.size |>.drop
      (image.initialHeap.size/2+1)).length →
    ∃ pivot target,
      Full.dispatchLabel
        (List.range image.initialHeap.size |>.drop
          (image.initialHeap.size/2+1)) = 50000+pivot ∧
      lookupLabel image.labels (50000+pivot) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 3 =
        ([0x3d] ++ wordBytes (32768+4*pivot)).map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeLabel5TestCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeLabel5TestCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeLabel5TestCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeLabel5_test_bytes]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeLabel5RouteCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeLabel5RouteCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeLabel5RouteCodeProvenance]
  grind (gen := 40) (splits := 40) (ematch := 30) only
    [→ assemble_nativeLabel5_route_bytes, → assemble_rawLabel415]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchRootCmpCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchRootCmpCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchRootCmpCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeDispatchRoot_cmp_bytes]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchRootCmpEqualBranchCode_satisfies
    (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchRootCmpEqualBranchCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,
    NativeDispatchRootCmpEqualBranchCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeDispatchRoot_cmp_equalBranch_bytes]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchRootBelowRightCode_satisfies
    (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchRootBelowRightCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchRootBelowRightCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeDispatchRoot_belowRight_bytes]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchLeftChildCmpCode_satisfies
    (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchLeftChildCmpCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchLeftChildCmpCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeDispatchLeftChild_cmp_bytes]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeDispatchRightChildCmpCode_satisfies
    (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchRightChildCmpCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchRightChildCmpCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeDispatchRightChild_cmp_bytes]

theorem fullCompile_nativeLabel5TestCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeLabel5TestCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeLabel5TestCode_satisfies source) compiled

theorem fullCompile_nativeLabel5RouteCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeLabel5RouteCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeLabel5RouteCode_satisfies source) compiled

theorem fullCompile_nativeDispatchRootCmpCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeDispatchRootCmpCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchRootCmpCode_satisfies source) compiled

theorem fullCompile_nativeDispatchRootCmpEqualBranchCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeDispatchRootCmpEqualBranchCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchRootCmpEqualBranchCode_satisfies source) compiled

theorem fullCompile_nativeDispatchRootBelowRightCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeDispatchRootBelowRightCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchRootBelowRightCode_satisfies source) compiled

theorem fullCompile_nativeDispatchLeftChildCmpCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeDispatchLeftChildCmpCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchLeftChildCmpCode_satisfies source) compiled

theorem fullCompile_nativeDispatchRightChildCmpCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeDispatchRightChildCmpCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeDispatchRightChildCmpCode_satisfies source) compiled

def nativeLabel5TestBytes : List Nat := [0x85,0xc0]

def NativeLabel5TestLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    (nativeLabel5TestBytes.map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

theorem nativeLabel5TestLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 2 =
      nativeLabel5TestBytes.map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeLabel5TestLoaded image machine target := by
  intro i byte selected
  have bound : i < 2 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeLabel5TestBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

theorem NativeLabel5TestLoaded.memory_frame {image : Image}
    {before after : State} {target : Nat}
    (loaded : NativeLabel5TestLoaded image before target)
    (memory : after.memory = before.memory) :
    NativeLabel5TestLoaded image after target := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

def nativeLabel5TestInstruction : RuntimeCore.Instruction :=
  .base (.testWord .ax .ax)

theorem nativeLabel5_test_decode (suffix : List Nat) :
    ArchitectureCore.decode (nativeLabel5TestBytes ++ suffix) =
      some (.base nativeLabel5TestInstruction,2) := by
  rfl

theorem fetch_nativeLabel5Test {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeLabel5TestLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    (fetch machine).take 2 = nativeLabel5TestBytes := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 target + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+i) := by
    simpa using BitVec.ofNat_add_ofNat target i
  rw [address 0,address 1]
  have byte0 := loaded 0 (BitVec.ofNat 8 0x85) (by decide)
  have byte1 := loaded 1 (BitVec.ofNat 8 0xc0) (by decide)
  rw [byte0,byte1]
  simp [nativeLabel5TestBytes,BitVec.toNat_ofNat]

theorem nativeLabel5_test_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeLabel5TestLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel5TestInstruction 2 machine) := by
  have fetched := fetch_nativeLabel5Test loaded cs ip
  have decoded := nativeLabel5_test_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeLabel5TestInstruction,2,decoded,
    .base false nativeLabel5TestInstruction 2 machine⟩

def nativeDispatchRootPointer (image : Image) : Nat :=
  32768+4*(image.initialHeap.size/2)

def nativeDispatchRootCmpBytes (image : Image) : List Nat :=
  [0x3d] ++ wordBytes (nativeDispatchRootPointer image)

def NativeDispatchRootCmpLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    ((nativeDispatchRootCmpBytes image).map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

def nativeDispatchRootCmpEqualBranchBytes (image : Image) : List Nat :=
  nativeDispatchRootCmpBytes image ++ [0x74,0x03]

def NativeDispatchRootCmpEqualBranchLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    ((nativeDispatchRootCmpEqualBranchBytes image).map (BitVec.ofNat 8))[i]? =
      some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

def nativeDispatchRootNodePrefixBytes (image : Image) (target branchTarget : Nat) :
    List Nat :=
  nativeDispatchRootCmpBytes image ++ [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes branchTarget (target+11)

def NativeDispatchRootNodePrefixLoaded (image : Image) (machine : State)
    (target branchTarget : Nat) : Prop :=
  ∀ i byte,
    ((nativeDispatchRootNodePrefixBytes image target branchTarget).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

theorem nativeDispatchRootNodePrefixLoaded_of_code {image : Image}
    {machine : State} {target branchTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 11 =
      (nativeDispatchRootNodePrefixBytes image target branchTarget).map
        (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeDispatchRootNodePrefixLoaded image machine target branchTarget := by
  intro i byte selected
  have bound : i < 11 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
      relativeBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

theorem NativeDispatchRootNodePrefixLoaded.memory_frame {image : Image}
    {before after : State} {target branchTarget : Nat}
    (loaded : NativeDispatchRootNodePrefixLoaded image before target branchTarget)
    (memory : after.memory = before.memory) :
    NativeDispatchRootNodePrefixLoaded image after target branchTarget := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

def nativeDispatchRootBelowRightBytes (target leftTarget rightTarget : Nat) :
    List Nat :=
  [0x72,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes leftTarget (target+19) ++ [0xe9] ++
    relativeBytes rightTarget (target+22)

def nativeDispatchRootBelowRightByte (target leftTarget rightTarget index : Nat) :
    Byte :=
  BitVec.ofNat 8
    ((nativeDispatchRootBelowRightBytes target leftTarget rightTarget)[index]?.getD 0)

def NativeDispatchRootBelowRightLoaded (image : Image) (machine : State)
    (target leftTarget rightTarget : Nat) : Prop :=
  ∀ index, index < 11 →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+11+index))) =
        nativeDispatchRootBelowRightByte target leftTarget rightTarget index

theorem nativeDispatchRootBelowRightLoaded_of_code {image : Image}
    {machine : State} {target leftTarget rightTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop ((target-image.layout.codeStart)+11)).take 11 =
      (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).map
        (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget := by
  intro index indexBound
  have same := congrArg (fun bytes : List Byte => bytes[index]?) code
  simp only [List.getElem?_take,indexBound,if_pos,List.getElem?_drop,
    List.getElem?_map] at same
  have sourceBound : index <
      (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).length := by
    simpa [nativeDispatchRootBelowRightBytes,relativeBytes,wordBytes]
      using indexBound
  have selected := List.getElem?_eq_getElem sourceBound
  rw [selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+11+index)
    (nativeDispatchRootBelowRightByte target leftTarget rightTarget index) (by
      simpa [nativeDispatchRootBelowRightByte,selected] using same)
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+11+index) = target+11+index := by omega
  simpa [address] using memoryByte

theorem NativeDispatchRootBelowRightLoaded.memory_frame {image : Image}
    {before after : State} {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image before
      target leftTarget rightTarget)
    (memory : after.memory = before.memory) :
    NativeDispatchRootBelowRightLoaded image after
      target leftTarget rightTarget := by
  intro index bound
  rw [memory]
  exact loaded index bound

theorem fetch_nativeDispatchRootBelowRight_three {image : Image}
    {machine : State} {target leftTarget rightTarget offset : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (offsetBound : offset+3 ≤ 11)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+11+offset)) :
    (fetch machine).take 3 =
      [(nativeDispatchRootBelowRightByte target leftTarget rightTarget offset).toNat,
       (nativeDispatchRootBelowRightByte target leftTarget rightTarget
         (offset+1)).toNat,
       (nativeDispatchRootBelowRightByte target leftTarget rightTarget
         (offset+2)).toNat] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+11+offset) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+11+(offset+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  simp only [Nat.add_zero]
  rw [loaded offset (by omega),loaded (offset+1) (by omega),
    loaded (offset+2) (by omega)]

theorem fetch_nativeDispatchRootBelowBranch {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+11)) :
    (fetch machine).take 2 = [0x72,0x03] := by
  have three := fetch_nativeDispatchRootBelowRight_three loaded
    (offset := 0) (by omega) cs (by simpa using ip)
  have firstTwo := congrArg (List.take 2) three
  simpa [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,
    relativeBytes,wordBytes,List.take_take] using firstTwo

theorem fetch_nativeDispatchRootBelowSkip {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+13)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  have three := fetch_nativeDispatchRootBelowRight_three loaded
    (offset := 2) (by omega) cs (by
      rw [ip])
  simpa [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,
    relativeBytes,wordBytes] using three

theorem fetch_nativeDispatchRootBelowLeftJump {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+16)) :
    (fetch machine).take 3 = [0xe9] ++ relativeBytes leftTarget (target+19) := by
  have three := fetch_nativeDispatchRootBelowRight_three loaded
    (offset := 5) (by omega) cs (by
      rw [ip])
  simp [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,
    relativeBytes,wordBytes,BitVec.toNat_ofNat] at three ⊢
  omega

theorem fetch_nativeDispatchRootRightJump {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+19)) :
    (fetch machine).take 3 = [0xe9] ++ relativeBytes rightTarget (target+22) := by
  have three := fetch_nativeDispatchRootBelowRight_three loaded
    (offset := 8) (by omega) cs (by
      rw [ip])
  simp [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,
    relativeBytes,wordBytes,BitVec.toNat_ofNat] at three ⊢
  omega

def nativeDispatchRootBelowLeftJumpInstruction (target leftTarget : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (leftTarget+65536-(target+19)))

def nativeDispatchRootRightJumpInstruction (target rightTarget : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (rightTarget+65536-(target+22)))

def nativeDispatchRootBelowSkipInstruction : RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 3)

theorem nativeDispatchRoot_belowSkip_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0xe9,0x03,0x00] ++ suffix) =
      some (.base nativeDispatchRootBelowSkipInstruction,3) := by
  rfl

theorem nativeDispatchRoot_belowBranch_step {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+11)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine) := by
  have fetched := fetch_nativeDispatchRootBelowBranch loaded cs ip
  have decoded := nativeCons_label6_guardBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsGuardBranchInstruction,2,decoded,
    .base false nativeConsGuardBranchInstruction 2 machine⟩

theorem nativeDispatchRoot_belowSkip_step {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+13)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3 machine) := by
  have fetched := fetch_nativeDispatchRootBelowSkip loaded cs ip
  have decoded := nativeDispatchRoot_belowSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootBelowSkipInstruction,3,decoded,
    .base false nativeDispatchRootBelowSkipInstruction 3 machine⟩

theorem nativeDispatchRoot_belowLeftJump_decode (target leftTarget : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes leftTarget (target+19)) ++ suffix) =
        some (.base
          (nativeDispatchRootBelowLeftJumpInstruction target leftTarget),3) := by
  simpa [nativeDispatchRootBelowLeftJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+16) leftTarget suffix

theorem nativeDispatchRoot_rightJump_decode (target rightTarget : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes rightTarget (target+22)) ++ suffix) =
        some (.base
          (nativeDispatchRootRightJumpInstruction target rightTarget),3) := by
  simpa [nativeDispatchRootRightJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+19) rightTarget suffix

theorem nativeDispatchRoot_belowLeftJump_step {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+16)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3 machine) := by
  have fetched := fetch_nativeDispatchRootBelowLeftJump loaded cs ip
  have decoded := nativeDispatchRoot_belowLeftJump_decode target leftTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeDispatchRootBelowLeftJumpInstruction target leftTarget),3,
    decoded,.base false
      (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3 machine⟩

theorem nativeDispatchRoot_rightJump_step {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+19)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootRightJumpInstruction target rightTarget) 3 machine) := by
  have fetched := fetch_nativeDispatchRootRightJump loaded cs ip
  have decoded := nativeDispatchRoot_rightJump_decode target rightTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeDispatchRootRightJumpInstruction target rightTarget),3,
    decoded,.base false
      (nativeDispatchRootRightJumpInstruction target rightTarget) 3 machine⟩

theorem nativeDispatchRoot_belowBranch_ip_of_carry {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+11))
    (carry : machine.flags.carry = true) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).ip =
      BitVec.ofNat 16 (target+16) := by
  rw [nativeCons_guardBranch_ip,carry]
  simp [ip,signedByte,BitVec.ofNat_add_ofNat]

theorem nativeDispatchRoot_belowBranch_ip_of_not_carry {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+11))
    (carry : machine.flags.carry = false) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).ip =
      BitVec.ofNat 16 (target+13) := by
  rw [nativeCons_guardBranch_ip,carry]
  simp [ip,BitVec.ofNat_add_ofNat]

theorem nativeDispatchRoot_belowSkip_ip {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+13)) :
    (RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3 machine).ip =
      BitVec.ofNat 16 (target+19) := by
  simp [nativeDispatchRootBelowSkipInstruction,RuntimeCore.execute,setIp,ip,
    BitVec.ofNat_add_ofNat]

theorem nativeDispatchRoot_belowSkip_memory (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3
      machine).memory = machine.memory := by
  rfl

theorem nativeDispatchRoot_belowSkip_segments (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3
      machine).segments = machine.segments := by
  rfl

theorem nativeDispatchRoot_belowLeftJump_ip {machine : State}
    {target leftTarget : Nat} (bound : target+19 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+16)) :
    (RuntimeCore.execute false
      (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3 machine).ip =
        BitVec.ofNat 16 leftTarget := by
  exact resolvedRuntimePatch_execute_ip machine (target+16) leftTarget
    (by omega) ip

theorem nativeDispatchRoot_rightJump_ip {machine : State}
    {target rightTarget : Nat} (bound : target+22 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+19)) :
    (RuntimeCore.execute false
      (nativeDispatchRootRightJumpInstruction target rightTarget) 3 machine).ip =
        BitVec.ofNat 16 rightTarget := by
  exact resolvedRuntimePatch_execute_ip machine (target+19) rightTarget
    (by omega) ip

theorem nativeDispatchRoot_belowLeftJump_memory (machine : State)
    (target leftTarget : Nat) :
    (RuntimeCore.execute false
      (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3
      machine).memory = machine.memory := by rfl

theorem nativeDispatchRoot_belowLeftJump_segments (machine : State)
    (target leftTarget : Nat) :
    (RuntimeCore.execute false
      (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3
      machine).segments = machine.segments := by rfl

theorem nativeDispatchRoot_rightJump_memory (machine : State)
    (target rightTarget : Nat) :
    (RuntimeCore.execute false
      (nativeDispatchRootRightJumpInstruction target rightTarget) 3
      machine).memory = machine.memory := by rfl

theorem nativeDispatchRoot_rightJump_segments (machine : State)
    (target rightTarget : Nat) :
    (RuntimeCore.execute false
      (nativeDispatchRootRightJumpInstruction target rightTarget) 3
      machine).segments = machine.segments := by rfl

theorem nativeDispatchRootCmpEqualBranchLoaded_of_code {image : Image}
    {machine : State} {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 5 =
      (nativeDispatchRootCmpEqualBranchBytes image).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeDispatchRootCmpEqualBranchLoaded image machine target := by
  intro i byte selected
  have bound : i < 5 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeDispatchRootCmpEqualBranchBytes,nativeDispatchRootCmpBytes,
      wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

theorem NativeDispatchRootCmpEqualBranchLoaded.cmp {image : Image}
    {machine : State} {target : Nat}
    (loaded : NativeDispatchRootCmpEqualBranchLoaded image machine target) :
    NativeDispatchRootCmpLoaded image machine target := by
  intro i byte selected
  have bound : i < (nativeDispatchRootCmpBytes image).length := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeDispatchRootCmpBytes,wordBytes] using inside
  apply loaded i byte
  rw [nativeDispatchRootCmpEqualBranchBytes,List.map_append,
    List.getElem?_append_left (by simpa using bound)]
  exact selected

theorem NativeDispatchRootCmpEqualBranchLoaded.memory_frame {image : Image}
    {before after : State} {target : Nat}
    (loaded : NativeDispatchRootCmpEqualBranchLoaded image before target)
    (memory : after.memory = before.memory) :
    NativeDispatchRootCmpEqualBranchLoaded image after target := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

theorem nativeDispatchRootCmpLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 3 =
      (nativeDispatchRootCmpBytes image).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeDispatchRootCmpLoaded image machine target := by
  intro i byte selected
  have bound : i < 3 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeDispatchRootCmpBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

theorem NativeDispatchRootCmpLoaded.memory_frame {image : Image}
    {before after : State} {target : Nat}
    (loaded : NativeDispatchRootCmpLoaded image before target)
    (memory : after.memory = before.memory) :
    NativeDispatchRootCmpLoaded image after target := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

def nativeDispatchNodeCmpBytes (pivot : Nat) : List Nat :=
  [0x3d] ++ wordBytes (32768+4*pivot)

def NativeDispatchNodeCmpLoaded (image : Image) (machine : State)
    (pivot target : Nat) : Prop :=
  ∀ i byte,
    ((nativeDispatchNodeCmpBytes pivot).map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

theorem nativeDispatchNodeCmpLoaded_of_code {image : Image}
    {machine : State} {pivot target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 3 =
      (nativeDispatchNodeCmpBytes pivot).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeDispatchNodeCmpLoaded image machine pivot target := by
  intro i byte selected
  have bound : i < 3 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeDispatchNodeCmpBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

theorem NativeDispatchNodeCmpLoaded.memory_frame {image : Image}
    {before after : State} {pivot target : Nat}
    (loaded : NativeDispatchNodeCmpLoaded image before pivot target)
    (memory : after.memory = before.memory) :
    NativeDispatchNodeCmpLoaded image after pivot target := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

def nativeDispatchNodeCmpInstruction (pivot : Nat) : RuntimeCore.Instruction :=
  .compareWordImmediate .ax (BitVec.ofNat 16 (32768+4*pivot))

theorem nativeDispatchNode_cmp_decode (pivot : Nat) (suffix : List Nat) :
    ArchitectureCore.decode (nativeDispatchNodeCmpBytes pivot ++ suffix) =
      some (.base (nativeDispatchNodeCmpInstruction pivot),3) := by
  let pointer := 32768+4*pivot
  have pointerBytes : BitVec.ofNat 16
      (pointer%256+256*(pointer/256%256)) = BitVec.ofNat 16 pointer := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (0x3d::pointer%256::pointer/256%256::suffix) = none := by rfl
  change ArchitectureCore.decode
      (0x3d::pointer%256::pointer/256%256::suffix) =
    some (.base (.compareWordImmediate .ax (BitVec.ofNat 16 pointer)),3)
  simp [ArchitectureCore.decode,RuntimeCore.decode,logicNone,pointerBytes]

theorem fetch_nativeDispatchNodeCmp {image : Image} {machine : State}
    {pivot target : Nat}
    (loaded : NativeDispatchNodeCmpLoaded image machine pivot target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    (fetch machine).take 3 = nativeDispatchNodeCmpBytes pivot := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 target + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+i) := BitVec.ofNat_add_ofNat target i
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0x3d) (by
    simp [nativeDispatchNodeCmpBytes,wordBytes])
  have b1 := loaded 1
    (BitVec.ofNat 8 ((32768+4*pivot)%256)) (by
      simp [nativeDispatchNodeCmpBytes,wordBytes])
  have b2 := loaded 2
    (BitVec.ofNat 8 ((32768+4*pivot)/256%256)) (by
      simp [nativeDispatchNodeCmpBytes,wordBytes])
  rw [b0,b1,b2]
  simp [nativeDispatchNodeCmpBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeDispatchNode_cmp_step {image : Image} {machine : State}
    {pivot target : Nat}
    (loaded : NativeDispatchNodeCmpLoaded image machine pivot target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction pivot) 3
        machine) := by
  have fetched := fetch_nativeDispatchNodeCmp loaded cs ip
  have decoded := nativeDispatchNode_cmp_decode pivot ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeDispatchNodeCmpInstruction pivot),3,decoded,
    .base false (nativeDispatchNodeCmpInstruction pivot) 3 machine⟩

def nativeDispatchRootCmpInstruction (image : Image) :
    RuntimeCore.Instruction :=
  .compareWordImmediate .ax (BitVec.ofNat 16 (nativeDispatchRootPointer image))

theorem nativeDispatchRoot_cmp_decode (image : Image) (suffix : List Nat) :
    ArchitectureCore.decode (nativeDispatchRootCmpBytes image ++ suffix) =
      some (.base (nativeDispatchRootCmpInstruction image),3) := by
  let pointer := nativeDispatchRootPointer image
  have pointerBytes : BitVec.ofNat 16
      (pointer%256+256*(pointer/256%256)) = BitVec.ofNat 16 pointer := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (0x3d::pointer%256::pointer/256%256::suffix) = none := by rfl
  change ArchitectureCore.decode
      (0x3d::pointer%256::pointer/256%256::suffix) =
    some (.base (.compareWordImmediate .ax (BitVec.ofNat 16 pointer)),3)
  simp [ArchitectureCore.decode,RuntimeCore.decode,logicNone,pointerBytes]

theorem fetch_nativeDispatchRootCmp {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeDispatchRootCmpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    (fetch machine).take 3 = nativeDispatchRootCmpBytes image := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 target + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+i) := BitVec.ofNat_add_ofNat target i
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0x3d) (by
    simp [nativeDispatchRootCmpBytes,wordBytes])
  have b1 := loaded 1
    (BitVec.ofNat 8 (nativeDispatchRootPointer image % 256)) (by
      simp [nativeDispatchRootCmpBytes,wordBytes])
  have b2 := loaded 2
    (BitVec.ofNat 8 (nativeDispatchRootPointer image / 256 % 256)) (by
      simp [nativeDispatchRootCmpBytes,wordBytes])
  rw [b0,b1,b2]
  simp [nativeDispatchRootCmpBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeDispatchRoot_cmp_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeDispatchRootCmpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
        machine) := by
  have fetched := fetch_nativeDispatchRootCmp loaded cs ip
  have decoded := nativeDispatchRoot_cmp_decode image ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeDispatchRootCmpInstruction image),3,decoded,
    .base false (nativeDispatchRootCmpInstruction image) 3 machine⟩

theorem nativeDispatchRoot_equalBranch_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x74,0x03] ++ suffix) =
      some (.base (.base (.base (.core
        (.branch .equal (signedByte 0x03))))),2) := by
  rfl

def nativeDispatchRootEqualBranchInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .equal (signedByte 0x03))))

theorem fetch_nativeDispatchRootEqualBranch {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeDispatchRootCmpEqualBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    (fetch machine).take 2 = [0x74,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+3) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(3+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  have b3 := loaded 3 (BitVec.ofNat 8 0x74) (by
    simp [nativeDispatchRootCmpEqualBranchBytes,nativeDispatchRootCmpBytes,
      wordBytes])
  have b4 := loaded 4 (BitVec.ofNat 8 0x03) (by
    simp [nativeDispatchRootCmpEqualBranchBytes,nativeDispatchRootCmpBytes,
      wordBytes])
  rw [b3,b4]
  decide

theorem nativeDispatchRoot_equalBranch_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeDispatchRootCmpEqualBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeDispatchRootEqualBranch loaded cs ip
  have decoded := nativeDispatchRoot_equalBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualBranchInstruction,2,decoded,
    .base false nativeDispatchRootEqualBranchInstruction 2 machine⟩

theorem nativeDispatchRoot_cmp_ip (image : Image) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
      machine).ip = machine.ip+BitVec.ofNat 16 3 := by
  rfl

theorem nativeDispatchRoot_cmp_memory (image : Image) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
      machine).memory = machine.memory := by
  rfl

theorem nativeDispatchRoot_cmp_segments (image : Image) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
      machine).segments = machine.segments := by
  rfl

/-- The immediate comparison's defined ZF is exactly equality with the
    median source pointer. -/
theorem nativeDispatchRoot_cmp_zero (image : Image) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
      machine).flags.zero = true ↔
        machine.regs .ax = BitVec.ofNat 16 (nativeDispatchRootPointer image) := by
  change ((machine.regs .ax -
    BitVec.ofNat 16 (nativeDispatchRootPointer image)) == 0) = true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have leftBound := (machine.regs .ax).isLt
    have rightBound := (BitVec.ofNat 16
      (nativeDispatchRootPointer image)).isLt
    simp only [BitVec.toNat_sub,show (0 : Word).toNat=0 from by decide]
      at numeric
    omega
  · intro equal
    rw [equal]
    simp

/-- The same median comparison's carry flag is exactly unsigned ordering. -/
theorem nativeDispatchRoot_cmp_carry (image : Image) (machine : State) :
    (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
      machine).flags.carry = true ↔
        (machine.regs .ax).toNat <
          (BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat := by
  change (aluFlags .cmp (machine.regs .ax)
    (BitVec.ofNat 16 (nativeDispatchRootPointer image)) machine.flags).carry =
      true ↔ _
  exact cmp_carry _ _ _

theorem nativeDispatchRoot_equalBranch_ip (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).ip =
      if machine.flags.zero then machine.ip+2+signedByte 0x03
      else machine.ip+2 := by
  cases zero : machine.flags.zero <;>
    simp [nativeDispatchRootEqualBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,zero]

theorem nativeDispatchRoot_equalBranch_ip_of_zero {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+3))
    (zero : machine.flags.zero = true) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+8) := by
  rw [nativeDispatchRoot_equalBranch_ip,zero]
  simp [ip,signedByte,BitVec.ofNat_add_ofNat]

theorem nativeDispatchRoot_equalBranch_ip_of_not_zero {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+3))
    (zero : machine.flags.zero = false) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+5) := by
  rw [nativeDispatchRoot_equalBranch_ip,zero]
  simp [ip,BitVec.ofNat_add_ofNat]

def nativeDispatchRootEqualSkipInstruction : RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 3)

def nativeDispatchRootEqualJumpInstruction (target branchTarget : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (branchTarget+65536-(target+11)))

theorem nativeDispatchRoot_equalSkip_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0xe9,0x03,0x00] ++ suffix) =
      some (.base nativeDispatchRootEqualSkipInstruction,3) := by
  rfl

theorem nativeDispatchRoot_equalJump_decode (target branchTarget : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes branchTarget (target+11)) ++ suffix) =
        some (.base (nativeDispatchRootEqualJumpInstruction target branchTarget),3) := by
  simpa [nativeDispatchRootEqualJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+8) branchTarget suffix

theorem fetch_nativeDispatchRootEqualSkip {image : Image} {machine : State}
    {target branchTarget : Nat}
    (loaded : NativeDispatchRootNodePrefixLoaded image machine target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+5)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+5) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(5+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b5 := loaded 5 (BitVec.ofNat 8 0xe9) (by
    simp [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
      relativeBytes,wordBytes])
  have b6 := loaded 6 (BitVec.ofNat 8 0x03) (by
    simp [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
      relativeBytes,wordBytes])
  have b7 := loaded 7 (BitVec.ofNat 8 0x00) (by
    simp [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
      relativeBytes,wordBytes])
  rw [b5,b6,b7]
  decide

theorem fetch_nativeDispatchRootEqualJump {image : Image} {machine : State}
    {target branchTarget : Nat}
    (loaded : NativeDispatchRootNodePrefixLoaded image machine target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+8)) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes branchTarget (target+11) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+8) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(8+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b8 := loaded 8 (BitVec.ofNat 8 0xe9) (by
    simp [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
      relativeBytes,wordBytes])
  have b9 := loaded 9
    (BitVec.ofNat 8 ((branchTarget+65536-(target+11))%256)) (by
      simp [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
        relativeBytes,wordBytes])
  have b10 := loaded 10
    (BitVec.ofNat 8 ((branchTarget+65536-(target+11))/256%256)) (by
      simp [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
        relativeBytes,wordBytes]
      apply congrArg
      omega)
  rw [b8,b9,b10]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]
  omega

theorem nativeDispatchRoot_equalSkip_step {image : Image} {machine : State}
    {target branchTarget : Nat}
    (loaded : NativeDispatchRootNodePrefixLoaded image machine target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+5)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3 machine) := by
  have fetched := fetch_nativeDispatchRootEqualSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualSkipInstruction,3,decoded,
    .base false nativeDispatchRootEqualSkipInstruction 3 machine⟩

theorem nativeDispatchRoot_equalJump_step {image : Image} {machine : State}
    {target branchTarget : Nat}
    (loaded : NativeDispatchRootNodePrefixLoaded image machine target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+8)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootEqualJumpInstruction target branchTarget) 3 machine) := by
  have fetched := fetch_nativeDispatchRootEqualJump loaded cs ip
  have decoded := nativeDispatchRoot_equalJump_decode target branchTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeDispatchRootEqualJumpInstruction target branchTarget),3,
    decoded,.base false
      (nativeDispatchRootEqualJumpInstruction target branchTarget) 3 machine⟩

theorem nativeDispatchRoot_equalSkip_ip {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+5)) :
    (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3 machine).ip =
      BitVec.ofNat 16 (target+11) := by
  simp [nativeDispatchRootEqualSkipInstruction,RuntimeCore.execute,setIp,ip,
    BitVec.ofNat_add_ofNat]

theorem nativeDispatchRoot_equalJump_ip {machine : State}
    {target branchTarget : Nat} (bound : target+11 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+8)) :
    (RuntimeCore.execute false
      (nativeDispatchRootEqualJumpInstruction target branchTarget) 3 machine).ip =
        BitVec.ofNat 16 branchTarget := by
  exact resolvedRuntimePatch_execute_ip machine (target+8) branchTarget
    (by omega) ip

theorem nativeDispatchRoot_equalBranch_memory (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).memory = machine.memory := by
  cases zero : machine.flags.zero <;>
    simp [nativeDispatchRootEqualBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,zero]

theorem nativeDispatchRoot_equalBranch_flags (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).flags = machine.flags := by
  cases zero : machine.flags.zero <;>
    simp [nativeDispatchRootEqualBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,zero]

theorem nativeDispatchRoot_equalBranch_segments (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).segments = machine.segments := by
  cases zero : machine.flags.zero <;>
    simp [nativeDispatchRootEqualBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,zero]

theorem nativeDispatchRoot_equalSkip_memory (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
      machine).memory = machine.memory := by rfl

theorem nativeDispatchRoot_equalSkip_segments (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
      machine).segments = machine.segments := by rfl

theorem nativeDispatchRoot_equalJump_memory (machine : State)
    (target branchTarget : Nat) :
    (RuntimeCore.execute false
      (nativeDispatchRootEqualJumpInstruction target branchTarget) 3
      machine).memory = machine.memory := by rfl

theorem nativeDispatchRoot_equalJump_segments (machine : State)
    (target branchTarget : Nat) :
    (RuntimeCore.execute false
      (nativeDispatchRootEqualJumpInstruction target branchTarget) 3
      machine).segments = machine.segments := by rfl

theorem fullCompile_nativeDispatchRoot_cmp_step {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (loaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    ∃ target,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      (machine.ip = BitVec.ofNat 16 target →
        ArchitectureCore.Step machine
          (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
            machine)) := by
  obtain ⟨target,found,bound,code⟩ :=
    fullCompile_nativeDispatchRootCmpCode compiled positive
  refine ⟨target,found,?_⟩
  intro ip
  apply nativeDispatchRoot_cmp_step
    (nativeDispatchRootCmpLoaded_of_code bound (by
      simpa [nativeDispatchRootCmpBytes,nativeDispatchRootPointer] using code)
      loaded) cs ip

def fullCompileDispatchRootState (image : Image) (target : Nat) : State :=
  setIp (loadBiosImage image) (BitVec.ofNat 16 target)

theorem fullCompile_loadBiosImage_dispatchRoot_cmp_step
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size) :
    ∃ target,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      ArchitectureCore.Step (fullCompileDispatchRootState image target)
        (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
          (fullCompileDispatchRootState image target)) := by
  have loader := loaderCorrect text image compiled
  obtain ⟨target,found,bound,code⟩ :=
    fullCompile_nativeDispatchRootCmpCode compiled positive
  refine ⟨target,found,?_⟩
  have loadedState : CodeBytesLoaded image
      (fullCompileDispatchRootState image target) := by
    intro i byte selected
    simpa [fullCompileDispatchRootState,setIp] using
      loader.2.2.2.2.2.2.1 i byte selected
  have csState : (fullCompileDispatchRootState image target).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [fullCompileDispatchRootState,setIp] using loader.2.1
  exact nativeDispatchRoot_cmp_step
    (nativeDispatchRootCmpLoaded_of_code bound (by
      simpa [nativeDispatchRootCmpBytes,nativeDispatchRootPointer] using code)
      loadedState) csState rfl

theorem fullCompile_nativeDispatchJumpLoaded {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine) :
    ∃ target,
      lookupLabel image.labels
          (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok target ∧
      NativeDispatchJumpLoaded image machine target := by
  obtain ⟨target,found,code⟩ := fullCompile_dispatchJump compiled
  refine ⟨target,found,?_⟩
  intro index bound
  have same := congrArg (fun bytes : List Byte => bytes[index]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,
    List.getElem?_map] at same
  have selected : image.code[25+index]? =
      some (nativeDispatchJumpByte image target index) := by
    have alternatives : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases alternatives with rfl | rfl | rfl <;>
      simpa [nativeDispatchJumpByte,nativeDispatchJumpBytes,
        relativeBytes,wordBytes] using same
  have memoryByte := loaded (25+index)
    (nativeDispatchJumpByte image target index) selected
  have entry := (fullCompile_nativeEntry compiled).1
  simpa [entry,Nat.add_assoc] using memoryByte

theorem NativeDispatchJumpLoaded.memory_frame {image : Image}
    {before after : State} {target : Nat}
    (loaded : NativeDispatchJumpLoaded image before target)
    (memory : after.memory = before.memory) :
    NativeDispatchJumpLoaded image after target := by
  intro index bound
  rw [memory]
  exact loaded index bound

theorem fetch_nativeDispatchJump {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeDispatchJumpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+25)) :
    (fetch machine).take 3 = nativeDispatchJumpBytes image target := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (index : Nat) :
      BitVec.ofNat 16 (image.entry+25) + BitVec.ofNat 16 index =
        BitVec.ofNat 16 (image.entry+25+index) := by
    simpa [Nat.add_assoc] using
      BitVec.ofNat_add_ofNat (image.entry+25) index
  rw [address 0,address 1,address 2,loaded 0 (by omega),
    loaded 1 (by omega),loaded 2 (by omega)]
  simp [nativeDispatchJumpByte,nativeDispatchJumpBytes,
    relativeBytes,wordBytes,BitVec.toNat_ofNat]

def nativeDispatchJumpInstruction (image : Image) (target : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (target+65536-(image.entry+28)))

theorem nativeDispatchJump_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeDispatchJumpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+25)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchJumpInstruction image target) 3 machine) := by
  have fetched := fetch_nativeDispatchJump loaded cs ip
  have decoded := resolvedRuntimePatch_prefix_decode
    (image.entry+25) target ((fetch machine).drop 3)
  have decoded' : ArchitectureCore.decode
      (nativeDispatchJumpBytes image target ++ (fetch machine).drop 3) =
      some (.base (nativeDispatchJumpInstruction image target),3) := by
    simpa [nativeDispatchJumpBytes,nativeDispatchJumpInstruction,Nat.add_assoc]
      using decoded
  rw [← fetched,List.take_append_drop] at decoded'
  exact ⟨.base (nativeDispatchJumpInstruction image target),3,
    decoded',
    .base false (nativeDispatchJumpInstruction image target) 3 machine⟩

theorem nativeDispatchJump_ip {image : Image} {machine : State}
    {target : Nat}
    (entryBound : image.entry+28 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+25)) :
    (RuntimeCore.execute false
      (nativeDispatchJumpInstruction image target) 3 machine).ip =
        BitVec.ofNat 16 target := by
  exact resolvedRuntimePatch_execute_ip machine (image.entry+25) target
    (by omega) ip

theorem nativeDispatchJump_memory (image : Image) (target : Nat)
    (machine : State) :
    (RuntimeCore.execute false (nativeDispatchJumpInstruction image target) 3
      machine).memory = machine.memory := by rfl

theorem nativeDispatchJump_segments (image : Image) (target : Nat)
    (machine : State) :
    (RuntimeCore.execute false (nativeDispatchJumpInstruction image target) 3
      machine).segments = machine.segments := by rfl

theorem nativeLabel4GuardExit_memory (machine : State) :
    (nativeLabel4GuardExit machine).memory = machine.memory := by
  cases carry : (nativeLabel4AfterCmp machine).flags.carry <;>
    simp [nativeLabel4GuardExit,carry,nativeLabel4SkipInstruction,
      nativeLabel4ErrorInstruction,RuntimeCore.execute,setIp,
      nativeLabel4AfterBranch_memory]

theorem nativeLabel4GuardExit_segments (machine : State) :
    (nativeLabel4GuardExit machine).segments = machine.segments := by
  cases carry : (nativeLabel4AfterCmp machine).flags.carry <;>
    simp [nativeLabel4GuardExit,carry,nativeLabel4SkipInstruction,
      nativeLabel4ErrorInstruction,RuntimeCore.execute,setIp,
      nativeLabel4AfterBranch_segments]

/-- After the proved successful stack guard, the actual source-dependent near
    jump executes from `entry+25` and lands at the compiler-resolved dispatch
    label.  This exposes the real dispatch entry without replacing it by a
    finite execution. -/
theorem fullCompile_nativeEntryAfterCall_dispatchJump_step {text : String}
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target,
      lookupLabel image.labels
          (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok target ∧
      ArchitectureCore.Step
        (nativeLabel4GuardExit (nativeEntryAfterCall image before))
        (RuntimeCore.execute false
          (nativeDispatchJumpInstruction image target) 3
          (nativeLabel4GuardExit (nativeEntryAfterCall image before))) ∧
      (RuntimeCore.execute false
        (nativeDispatchJumpInstruction image target) 3
        (nativeLabel4GuardExit (nativeEntryAfterCall image before))).ip =
          BitVec.ofNat 16 target := by
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  obtain ⟨target,found,jumpLoaded⟩ :=
    fullCompile_nativeDispatchJumpLoaded compiled entry.nativeCode
  have guard := fullCompile_nativeEntryAfterCall_label4_guard_success
    compiled resources initial loaded
  obtain ⟨sameTarget,_sameFound,code⟩ := fullCompile_dispatchJump compiled
  have targetSame : sameTarget = target := by
    rw [found] at _sameFound
    exact (Except.ok.inj _sameFound).symm
  subst sameTarget
  have codeLength : 28 ≤ image.code.length := by
    have lengthEq := congrArg List.length code
    simp [relativeBytes,wordBytes] at lengthEq
    omega
  have entryEq := (fullCompile_nativeEntry compiled).1
  have entryBound : image.entry+28 ≤ 65536 := by
    have codeBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  let afterGuard := nativeLabel4GuardExit (nativeEntryAfterCall image before)
  have loadedAfter : NativeDispatchJumpLoaded image afterGuard target :=
    jumpLoaded.memory_frame (nativeLabel4GuardExit_memory _)
  have csAfter : afterGuard.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact entry.codeSegment
  have step := nativeDispatchJump_step loadedAfter csAfter guard.2
  refine ⟨target,found,step,?_⟩
  exact nativeDispatchJump_ip entryBound guard.2

def nativeDispatchAfterJump (image : Image) (target : Nat)
    (before : State) : State :=
  RuntimeCore.execute false (nativeDispatchJumpInstruction image target) 3
    (nativeLabel4GuardExit (nativeEntryAfterCall image before))

/-- When the source heap is empty, the compiler's source-dependent dispatch
    jump resolves to label 5.  Loader-provided memory then decodes and executes
    the real `TEST AX, AX` instruction at that assembler-resolved address. -/
theorem fullCompile_nativeEntry_emptyDispatch_label5Test_steps
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (empty : image.initialHeap.size = 0)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target,
      lookupLabel image.labels 5 = .ok target ∧
      ArchitectureCore.Step
        (nativeLabel4GuardExit (nativeEntryAfterCall image before))
        (nativeDispatchAfterJump image target before) ∧
      ArchitectureCore.Step (nativeDispatchAfterJump image target before)
        (RuntimeCore.execute false nativeLabel5TestInstruction 2
          (nativeDispatchAfterJump image target before)) := by
  obtain ⟨jumpTarget,jumpFound,jumpStep,jumpIp⟩ :=
    fullCompile_nativeEntryAfterCall_dispatchJump_step
      compiled resources initial loaded
  have dispatchEmpty :
      Full.dispatchLabel (List.range image.initialHeap.size) = 5 := by
    simp [empty,Full.dispatchLabel]
  rw [dispatchEmpty] at jumpFound
  obtain ⟨target,found,bound,code⟩ :=
    fullCompile_nativeLabel5TestCode compiled
  have targetEq : jumpTarget = target := by
    rw [found] at jumpFound
    exact (Except.ok.inj jumpFound).symm
  subst jumpTarget
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have testEntry : NativeLabel5TestLoaded image
      (nativeEntryAfterCall image before) target :=
    nativeLabel5TestLoaded_of_code bound (by
      simpa [nativeLabel5TestBytes] using code) entry.nativeCode
  have testJump : NativeLabel5TestLoaded image
      (nativeDispatchAfterJump image target before) target := by
    apply testEntry.memory_frame
    rw [nativeDispatchAfterJump,nativeDispatchJump_memory]
    exact nativeLabel4GuardExit_memory _
  have csGuard :
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact entry.codeSegment
  have csJump : (nativeDispatchAfterJump image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp] using csGuard
  have testStep := nativeLabel5_test_step testJump csJump (by
    simpa [nativeDispatchAfterJump] using jumpIp)
  refine ⟨target,found,?_,testStep⟩
  simpa [nativeDispatchAfterJump] using jumpStep

/-- For every successful full compilation with a nonempty source heap, the
    successful native guard path executes the relocated dispatcher jump and
    then the actual median-root `CMP AX, imm16` as two consecutive decoder
    steps over loader-provided memory. -/
theorem fullCompile_nativeEntry_dispatchJump_rootCmp_steps {text : String}
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      ArchitectureCore.Step
        (nativeLabel4GuardExit (nativeEntryAfterCall image before))
        (nativeDispatchAfterJump image target before) ∧
      ArchitectureCore.Step (nativeDispatchAfterJump image target before)
        (RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
          (nativeDispatchAfterJump image target before)) := by
  obtain ⟨jumpTarget,jumpFound,jumpStep,jumpIp⟩ :=
    fullCompile_nativeEntryAfterCall_dispatchJump_step
      compiled resources initial loaded
  have labelEq := dispatchLabel_range_of_positive positive
  rw [labelEq] at jumpFound
  obtain ⟨target,found,bound,code⟩ :=
    fullCompile_nativeDispatchRootCmpCode compiled positive
  have targetEq : jumpTarget = target := by
    rw [found] at jumpFound
    exact (Except.ok.inj jumpFound).symm
  subst jumpTarget
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have rootLoadedEntry : NativeDispatchRootCmpLoaded image
      (nativeEntryAfterCall image before) target :=
    nativeDispatchRootCmpLoaded_of_code bound (by
      simpa [nativeDispatchRootCmpBytes,nativeDispatchRootPointer] using code)
      entry.nativeCode
  have rootLoadedGuard : NativeDispatchRootCmpLoaded image
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)) target :=
    rootLoadedEntry.memory_frame (nativeLabel4GuardExit_memory _)
  have rootLoadedJump : NativeDispatchRootCmpLoaded image
      (nativeDispatchAfterJump image target before) target := by
    apply rootLoadedGuard.memory_frame
    simp [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp]
  have csGuard :
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact entry.codeSegment
  have csJump : (nativeDispatchAfterJump image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp] using csGuard
  have rootStep := nativeDispatchRoot_cmp_step rootLoadedJump csJump (by
    simpa [nativeDispatchAfterJump] using jumpIp)
  refine ⟨target,found,?_,rootStep⟩
  simpa [nativeDispatchAfterJump] using jumpStep

def nativeDispatchAfterRootCmp (image : Image) (target : Nat)
    (before : State) : State :=
  RuntimeCore.execute false (nativeDispatchRootCmpInstruction image) 3
    (nativeDispatchAfterJump image target before)

def nativeDispatchAfterRootEqualBranch (image : Image) (target : Nat)
    (before : State) : State :=
  RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
    (nativeDispatchAfterRootCmp image target before)

/-- The nonempty full-image path now reaches the first genuine dispatch case
    split.  The taken and fall-through IPs are derived from the real CMP ZF;
    this theorem intentionally stops before executing either following near
    jump. -/
theorem fullCompile_nativeEntry_dispatchRoot_equalBranch_steps
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target branchTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels (1000+image.initialHeap.size/2) =
        .ok branchTarget ∧
      ArchitectureCore.Step
        (nativeLabel4GuardExit (nativeEntryAfterCall image before))
        (nativeDispatchAfterJump image target before) ∧
      ArchitectureCore.Step (nativeDispatchAfterJump image target before)
        (nativeDispatchAfterRootCmp image target before) ∧
      ArchitectureCore.Step (nativeDispatchAfterRootCmp image target before)
        (nativeDispatchAfterRootEqualBranch image target before) ∧
      ((nativeDispatchAfterJump image target before).regs .ax =
          BitVec.ofNat 16 (nativeDispatchRootPointer image) →
        (nativeDispatchAfterRootEqualBranch image target before).ip =
          BitVec.ofNat 16 (target+8)) ∧
      ((nativeDispatchAfterJump image target before).regs .ax ≠
          BitVec.ofNat 16 (nativeDispatchRootPointer image) →
        (nativeDispatchAfterRootEqualBranch image target before).ip =
          BitVec.ofNat 16 (target+5)) := by
  obtain ⟨target,found,jumpStep,cmpStep⟩ :=
    fullCompile_nativeEntry_dispatchJump_rootCmp_steps
      compiled positive resources initial loaded
  obtain ⟨codeTarget,branchTarget,codeFound,branchFound,bound,code,_fullCode⟩ :=
    fullCompile_nativeDispatchRootCmpEqualBranchCode compiled positive
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  obtain ⟨jumpTarget,jumpFound,_jumpStep,jumpIp⟩ :=
    fullCompile_nativeEntryAfterCall_dispatchJump_step
      compiled resources initial loaded
  have labelEq := dispatchLabel_range_of_positive positive
  rw [labelEq,found] at jumpFound
  have jumpTargetEq : jumpTarget = target := (Except.ok.inj jumpFound).symm
  subst jumpTarget
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have fiveEntry : NativeDispatchRootCmpEqualBranchLoaded image
      (nativeEntryAfterCall image before) target :=
    nativeDispatchRootCmpEqualBranchLoaded_of_code bound (by
      simpa [nativeDispatchRootCmpEqualBranchBytes,nativeDispatchRootCmpBytes,
        nativeDispatchRootPointer] using code) entry.nativeCode
  have fiveGuard : NativeDispatchRootCmpEqualBranchLoaded image
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)) target :=
    fiveEntry.memory_frame (nativeLabel4GuardExit_memory _)
  have fiveJump : NativeDispatchRootCmpEqualBranchLoaded image
      (nativeDispatchAfterJump image target before) target := by
    apply fiveGuard.memory_frame
    simp [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp]
  have fiveCmp : NativeDispatchRootCmpEqualBranchLoaded image
      (nativeDispatchAfterRootCmp image target before) target := by
    apply fiveJump.memory_frame
    exact nativeDispatchRoot_cmp_memory image _
  have csGuard :
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact entry.codeSegment
  have csJump : (nativeDispatchAfterJump image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp] using csGuard
  have csCmp : (nativeDispatchAfterRootCmp image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_segments]
    exact csJump
  have ipCmp : (nativeDispatchAfterRootCmp image target before).ip =
      BitVec.ofNat 16 (target+3) := by
    have jumpIp' : (nativeDispatchAfterJump image target before).ip =
        BitVec.ofNat 16 target := by
      simpa [nativeDispatchAfterJump] using jumpIp
    rw [nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_ip,jumpIp']
    simp [BitVec.ofNat_add_ofNat]
  have branchStep : ArchitectureCore.Step
      (nativeDispatchAfterRootCmp image target before)
      (nativeDispatchAfterRootEqualBranch image target before) := by
    apply nativeDispatchRoot_equalBranch_step fiveCmp csCmp ipCmp
  refine ⟨target,branchTarget,found,branchFound,jumpStep,cmpStep,branchStep,?_,?_⟩
  · intro equal
    have zero : (nativeDispatchAfterRootCmp image target before).flags.zero =
        true := (nativeDispatchRoot_cmp_zero image
          (nativeDispatchAfterJump image target before)).2 equal
    exact nativeDispatchRoot_equalBranch_ip_of_zero ipCmp zero
  · intro different
    have zero : (nativeDispatchAfterRootCmp image target before).flags.zero =
        false := by
      cases value : (nativeDispatchAfterRootCmp image target before).flags.zero with
      | false => rfl
      | true =>
        exact False.elim (different ((nativeDispatchRoot_cmp_zero image
          (nativeDispatchAfterJump image target before)).1 value))
    exact nativeDispatchRoot_equalBranch_ip_of_not_zero ipCmp zero

def nativeDispatchAfterRootEqualSkip (image : Image) (target : Nat)
    (before : State) : State :=
  RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
    (nativeDispatchAfterRootEqualBranch image target before)

def nativeDispatchAfterRootEqualJump (image : Image) (target branchTarget : Nat)
    (before : State) : State :=
  RuntimeCore.execute false
    (nativeDispatchRootEqualJumpInstruction target branchTarget) 3
    (nativeDispatchAfterRootEqualBranch image target before)

def nativeDispatchAfterRootBelowBranch (image : Image) (target : Nat)
    (before : State) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (nativeDispatchAfterRootEqualSkip image target before)

def nativeDispatchAfterRootBelowSkip (image : Image) (target : Nat)
    (before : State) : State :=
  RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3
    (nativeDispatchAfterRootBelowBranch image target before)

def nativeDispatchAfterRootBelowLeftJump (image : Image) (target leftTarget : Nat)
    (before : State) : State :=
  RuntimeCore.execute false
    (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3
    (nativeDispatchAfterRootBelowBranch image target before)

def nativeDispatchAfterRootRightJump (image : Image) (target rightTarget : Nat)
    (before : State) : State :=
  RuntimeCore.execute false
    (nativeDispatchRootRightJumpInstruction target rightTarget) 3
    (nativeDispatchAfterRootBelowSkip image target before)

theorem nativeDispatchAfterRootBelowLeftJump_memory (image : Image)
    (target leftTarget : Nat) (before : State) :
    (nativeDispatchAfterRootBelowLeftJump image target leftTarget before).memory =
      (nativeEntryAfterCall image before).memory := by
  rw [nativeDispatchAfterRootBelowLeftJump,
    nativeDispatchRoot_belowLeftJump_memory]
  rw [nativeDispatchAfterRootBelowBranch,nativeCons_guardBranch_memory,
    nativeDispatchAfterRootEqualSkip,nativeDispatchRoot_equalSkip_memory,
    nativeDispatchAfterRootEqualBranch,nativeDispatchRoot_equalBranch_memory,
    nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_memory,
    nativeDispatchAfterJump,nativeDispatchJump_memory]
  exact nativeLabel4GuardExit_memory _

theorem nativeDispatchAfterRootRightJump_memory (image : Image)
    (target rightTarget : Nat) (before : State) :
    (nativeDispatchAfterRootRightJump image target rightTarget before).memory =
      (nativeEntryAfterCall image before).memory := by
  rw [nativeDispatchAfterRootRightJump,nativeDispatchRoot_rightJump_memory]
  rw [nativeDispatchAfterRootBelowSkip,nativeDispatchRoot_belowSkip_memory,
    nativeDispatchAfterRootBelowBranch,nativeCons_guardBranch_memory,
    nativeDispatchAfterRootEqualSkip,nativeDispatchRoot_equalSkip_memory,
    nativeDispatchAfterRootEqualBranch,nativeDispatchRoot_equalBranch_memory,
    nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_memory,
    nativeDispatchAfterJump,nativeDispatchJump_memory]
  exact nativeLabel4GuardExit_memory _

theorem nativeDispatchAfterRootBelowLeftJump_segments (image : Image)
    (target leftTarget : Nat) (before : State) :
    (nativeDispatchAfterRootBelowLeftJump image target leftTarget before).segments =
      (nativeEntryAfterCall image before).segments := by
  rw [nativeDispatchAfterRootBelowLeftJump,
    nativeDispatchRoot_belowLeftJump_segments]
  rw [nativeDispatchAfterRootBelowBranch,nativeCons_guardBranch_segments,
    nativeDispatchAfterRootEqualSkip,nativeDispatchRoot_equalSkip_segments,
    nativeDispatchAfterRootEqualBranch,nativeDispatchRoot_equalBranch_segments,
    nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_segments,
    nativeDispatchAfterJump,nativeDispatchJump_segments]
  exact nativeLabel4GuardExit_segments _

theorem nativeDispatchAfterRootRightJump_segments (image : Image)
    (target rightTarget : Nat) (before : State) :
    (nativeDispatchAfterRootRightJump image target rightTarget before).segments =
      (nativeEntryAfterCall image before).segments := by
  rw [nativeDispatchAfterRootRightJump,nativeDispatchRoot_rightJump_segments]
  rw [nativeDispatchAfterRootBelowSkip,nativeDispatchRoot_belowSkip_segments,
    nativeDispatchAfterRootBelowBranch,nativeCons_guardBranch_segments,
    nativeDispatchAfterRootEqualSkip,nativeDispatchRoot_equalSkip_segments,
    nativeDispatchAfterRootEqualBranch,nativeDispatchRoot_equalBranch_segments,
    nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_segments,
    nativeDispatchAfterJump,nativeDispatchJump_segments]
  exact nativeLabel4GuardExit_segments _

/-- Continue both outcomes of the actual root JE through the assembler's two
    following near jumps.  Equality executes the relocated E9 and reaches the
    resolved source-label target; inequality executes E9 +3 and reaches the
    following below/right dispatch block at root+11. -/
theorem fullCompile_nativeEntry_dispatchRoot_equalJump_paths
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target branchTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels (1000+image.initialHeap.size/2) =
        .ok branchTarget ∧
      ((nativeDispatchAfterJump image target before).regs .ax =
          BitVec.ofNat 16 (nativeDispatchRootPointer image) →
        ArchitectureCore.Step
          (nativeDispatchAfterRootEqualBranch image target before)
          (nativeDispatchAfterRootEqualJump image target branchTarget before) ∧
        (nativeDispatchAfterRootEqualJump image target branchTarget before).ip =
          BitVec.ofNat 16 branchTarget) ∧
      ((nativeDispatchAfterJump image target before).regs .ax ≠
          BitVec.ofNat 16 (nativeDispatchRootPointer image) →
        ArchitectureCore.Step
          (nativeDispatchAfterRootEqualBranch image target before)
          (nativeDispatchAfterRootEqualSkip image target before) ∧
        (nativeDispatchAfterRootEqualSkip image target before).ip =
          BitVec.ofNat 16 (target+11)) := by
  obtain ⟨target,branchTarget,found,branchFound,_jumpStep,_cmpStep,
      _branchStep,equalIp,differentIp⟩ :=
    fullCompile_nativeEntry_dispatchRoot_equalBranch_steps
      compiled positive resources initial loaded
  obtain ⟨codeTarget,codeBranchTarget,codeFound,codeBranchFound,bound,
      _prefixCode,fullCode⟩ :=
    fullCompile_nativeDispatchRootCmpEqualBranchCode compiled positive
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have branchTargetEq : codeBranchTarget = branchTarget := by
    rw [branchFound] at codeBranchFound
    exact (Except.ok.inj codeBranchFound).symm
  subst codeBranchTarget
  have codeLength : (target-image.layout.codeStart)+11 ≤ image.code.length := by
    have lengthEq := congrArg List.length fullCode
    simp [relativeBytes,wordBytes] at lengthEq
    omega
  have targetBound : target+11 ≤ 65536 := by
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have nodeEntry : NativeDispatchRootNodePrefixLoaded image
      (nativeEntryAfterCall image before) target branchTarget :=
    nativeDispatchRootNodePrefixLoaded_of_code bound (by
      simpa [nativeDispatchRootNodePrefixBytes,nativeDispatchRootCmpBytes,
        nativeDispatchRootPointer] using fullCode) entry.nativeCode
  have nodeGuard : NativeDispatchRootNodePrefixLoaded image
      (nativeLabel4GuardExit (nativeEntryAfterCall image before))
      target branchTarget :=
    nodeEntry.memory_frame (nativeLabel4GuardExit_memory _)
  have nodeJump : NativeDispatchRootNodePrefixLoaded image
      (nativeDispatchAfterJump image target before) target branchTarget := by
    apply nodeGuard.memory_frame
    simp [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp]
  have nodeCmp : NativeDispatchRootNodePrefixLoaded image
      (nativeDispatchAfterRootCmp image target before) target branchTarget :=
    nodeJump.memory_frame (nativeDispatchRoot_cmp_memory image _)
  have nodeBranch : NativeDispatchRootNodePrefixLoaded image
      (nativeDispatchAfterRootEqualBranch image target before)
      target branchTarget :=
    nodeCmp.memory_frame (nativeDispatchRoot_equalBranch_memory _)
  have csGuard :
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact entry.codeSegment
  have csJump : (nativeDispatchAfterJump image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp] using csGuard
  have csCmp : (nativeDispatchAfterRootCmp image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_segments]
    exact csJump
  have csBranch :
      (nativeDispatchAfterRootEqualBranch image target before).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootEqualBranch,
      nativeDispatchRoot_equalBranch_segments]
    exact csCmp
  refine ⟨target,branchTarget,found,branchFound,?_,?_⟩
  · intro equal
    have ip := equalIp equal
    constructor
    · exact nativeDispatchRoot_equalJump_step nodeBranch csBranch ip
    · exact nativeDispatchRoot_equalJump_ip targetBound ip
  · intro different
    have ip := differentIp different
    constructor
    · exact nativeDispatchRoot_equalSkip_step nodeBranch csBranch ip
    · exact nativeDispatchRoot_equalSkip_ip ip

/-- Complete the median root's strict-less and strict-greater routes.  Each
    route executes only bytes emitted by the successful compiler and lands at
    the corresponding label resolved by that same assembly.  Recursive
    refinement of the selected subtree is deliberately a later theorem. -/
theorem fullCompile_nativeEntry_dispatchRoot_belowRight_paths
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target branchTarget leftTarget rightTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels (1000+image.initialHeap.size/2) =
        .ok branchTarget ∧
      lookupLabel image.labels (Full.dispatchLabel
        (List.range image.initialHeap.size |>.take
          (image.initialHeap.size/2))) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel
        (List.range image.initialHeap.size |>.drop
          (image.initialHeap.size/2+1))) = .ok rightTarget ∧
      (((nativeDispatchAfterJump image target before).regs .ax).toNat <
          (BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat →
        ArchitectureCore.Step
          (nativeDispatchAfterRootEqualBranch image target before)
          (nativeDispatchAfterRootEqualSkip image target before) ∧
        ArchitectureCore.Step
          (nativeDispatchAfterRootEqualSkip image target before)
          (nativeDispatchAfterRootBelowBranch image target before) ∧
        ArchitectureCore.Step
          (nativeDispatchAfterRootBelowBranch image target before)
          (nativeDispatchAfterRootBelowLeftJump image target leftTarget before) ∧
        (nativeDispatchAfterRootBelowLeftJump image target leftTarget before).ip =
          BitVec.ofNat 16 leftTarget) ∧
      ((BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat <
          ((nativeDispatchAfterJump image target before).regs .ax).toNat →
        ArchitectureCore.Step
          (nativeDispatchAfterRootEqualBranch image target before)
          (nativeDispatchAfterRootEqualSkip image target before) ∧
        ArchitectureCore.Step
          (nativeDispatchAfterRootEqualSkip image target before)
          (nativeDispatchAfterRootBelowBranch image target before) ∧
        ArchitectureCore.Step
          (nativeDispatchAfterRootBelowBranch image target before)
          (nativeDispatchAfterRootBelowSkip image target before) ∧
        ArchitectureCore.Step
          (nativeDispatchAfterRootBelowSkip image target before)
          (nativeDispatchAfterRootRightJump image target rightTarget before) ∧
        (nativeDispatchAfterRootRightJump image target rightTarget before).ip =
          BitVec.ofNat 16 rightTarget) := by
  obtain ⟨target,branchTarget,found,branchFound,equalPath,differentPath⟩ :=
    fullCompile_nativeEntry_dispatchRoot_equalJump_paths
      compiled positive resources initial loaded
  obtain ⟨codeTarget,leftTarget,rightTarget,codeFound,leftFound,rightFound,
      bound,code⟩ :=
    fullCompile_nativeDispatchRootBelowRightCode compiled positive
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have codeLength : (target-image.layout.codeStart)+22 ≤ image.code.length := by
    have lengthEq := congrArg List.length code
    simp [relativeBytes,wordBytes] at lengthEq
    omega
  have targetBound : target+22 ≤ 65536 := by
    have imageBound :=
      (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have blockEntry : NativeDispatchRootBelowRightLoaded image
      (nativeEntryAfterCall image before) target leftTarget rightTarget :=
    nativeDispatchRootBelowRightLoaded_of_code bound (by
      simpa [nativeDispatchRootBelowRightBytes] using code) entry.nativeCode
  have blockGuard : NativeDispatchRootBelowRightLoaded image
      (nativeLabel4GuardExit (nativeEntryAfterCall image before))
      target leftTarget rightTarget :=
    blockEntry.memory_frame (nativeLabel4GuardExit_memory _)
  have blockJump : NativeDispatchRootBelowRightLoaded image
      (nativeDispatchAfterJump image target before)
      target leftTarget rightTarget := by
    apply blockGuard.memory_frame
    simp [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp]
  have blockCmp : NativeDispatchRootBelowRightLoaded image
      (nativeDispatchAfterRootCmp image target before)
      target leftTarget rightTarget :=
    blockJump.memory_frame (nativeDispatchRoot_cmp_memory image _)
  have blockEqualBranch : NativeDispatchRootBelowRightLoaded image
      (nativeDispatchAfterRootEqualBranch image target before)
      target leftTarget rightTarget :=
    blockCmp.memory_frame (nativeDispatchRoot_equalBranch_memory _)
  have blockEqualSkip : NativeDispatchRootBelowRightLoaded image
      (nativeDispatchAfterRootEqualSkip image target before)
      target leftTarget rightTarget := by
    apply blockEqualBranch.memory_frame
    exact nativeDispatchRoot_equalSkip_memory _
  have blockBelowBranch : NativeDispatchRootBelowRightLoaded image
      (nativeDispatchAfterRootBelowBranch image target before)
      target leftTarget rightTarget := by
    apply blockEqualSkip.memory_frame
    exact nativeCons_guardBranch_memory _
  have blockBelowSkip : NativeDispatchRootBelowRightLoaded image
      (nativeDispatchAfterRootBelowSkip image target before)
      target leftTarget rightTarget := by
    apply blockBelowBranch.memory_frame
    exact nativeDispatchRoot_belowSkip_memory _
  have csGuard :
      (nativeLabel4GuardExit (nativeEntryAfterCall image before)).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel4GuardExit_segments]
    exact entry.codeSegment
  have csJump : (nativeDispatchAfterJump image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [nativeDispatchAfterJump,nativeDispatchJumpInstruction,
      RuntimeCore.execute,setIp] using csGuard
  have csCmp : (nativeDispatchAfterRootCmp image target before).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootCmp,nativeDispatchRoot_cmp_segments]
    exact csJump
  have csEqualBranch :
      (nativeDispatchAfterRootEqualBranch image target before).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootEqualBranch,
      nativeDispatchRoot_equalBranch_segments]
    exact csCmp
  have csEqualSkip :
      (nativeDispatchAfterRootEqualSkip image target before).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootEqualSkip,nativeDispatchRoot_equalSkip_segments]
    exact csEqualBranch
  have csBelowBranch :
      (nativeDispatchAfterRootBelowBranch image target before).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootBelowBranch,nativeCons_guardBranch_segments]
    exact csEqualSkip
  have csBelowSkip :
      (nativeDispatchAfterRootBelowSkip image target before).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootBelowSkip,
      nativeDispatchRoot_belowSkip_segments]
    exact csBelowBranch
  refine ⟨target,branchTarget,leftTarget,rightTarget,found,branchFound,
    leftFound,rightFound,?_,?_⟩
  · intro less
    have different : (nativeDispatchAfterJump image target before).regs .ax ≠
        BitVec.ofNat 16 (nativeDispatchRootPointer image) := by
      intro equal
      rw [equal] at less
      omega
    obtain ⟨equalSkipStep,equalSkipIp⟩ := differentPath different
    have carryCmp :
        (nativeDispatchAfterRootCmp image target before).flags.carry = true :=
      (nativeDispatchRoot_cmp_carry image
        (nativeDispatchAfterJump image target before)).2 less
    have carryEqualBranch :
        (nativeDispatchAfterRootEqualBranch image target before).flags.carry = true := by
      rw [nativeDispatchAfterRootEqualBranch,
        nativeDispatchRoot_equalBranch_flags]
      exact carryCmp
    have carryEqualSkip :
        (nativeDispatchAfterRootEqualSkip image target before).flags.carry = true := by
      simpa [nativeDispatchAfterRootEqualSkip,
        nativeDispatchRootEqualSkipInstruction,RuntimeCore.execute,setIp]
        using carryEqualBranch
    have belowStep := nativeDispatchRoot_belowBranch_step
      blockEqualSkip csEqualSkip equalSkipIp
    have belowIp := nativeDispatchRoot_belowBranch_ip_of_carry
      equalSkipIp carryEqualSkip
    have leftStep := nativeDispatchRoot_belowLeftJump_step
      blockBelowBranch csBelowBranch belowIp
    refine ⟨equalSkipStep,belowStep,leftStep,?_⟩
    exact nativeDispatchRoot_belowLeftJump_ip (by omega) belowIp
  · intro greater
    have different : (nativeDispatchAfterJump image target before).regs .ax ≠
        BitVec.ofNat 16 (nativeDispatchRootPointer image) := by
      intro equal
      rw [equal] at greater
      omega
    obtain ⟨equalSkipStep,equalSkipIp⟩ := differentPath different
    have notCarryCmp :
        (nativeDispatchAfterRootCmp image target before).flags.carry = false := by
      cases carry :
          (nativeDispatchAfterRootCmp image target before).flags.carry with
      | false => rfl
      | true =>
        have less := (nativeDispatchRoot_cmp_carry image
          (nativeDispatchAfterJump image target before)).1 carry
        omega
    have notCarryEqualBranch :
        (nativeDispatchAfterRootEqualBranch image target before).flags.carry =
          false := by
      rw [nativeDispatchAfterRootEqualBranch,
        nativeDispatchRoot_equalBranch_flags]
      exact notCarryCmp
    have notCarryEqualSkip :
        (nativeDispatchAfterRootEqualSkip image target before).flags.carry =
          false := by
      simpa [nativeDispatchAfterRootEqualSkip,
        nativeDispatchRootEqualSkipInstruction,RuntimeCore.execute,setIp]
        using notCarryEqualBranch
    have belowStep := nativeDispatchRoot_belowBranch_step
      blockEqualSkip csEqualSkip equalSkipIp
    have belowIp := nativeDispatchRoot_belowBranch_ip_of_not_carry
      equalSkipIp notCarryEqualSkip
    have skipStep := nativeDispatchRoot_belowSkip_step
      blockBelowBranch csBelowBranch belowIp
    have skipIp := nativeDispatchRoot_belowSkip_ip belowIp
    have rightStep := nativeDispatchRoot_rightJump_step
      blockBelowSkip csBelowSkip skipIp
    refine ⟨equalSkipStep,belowStep,skipStep,rightStep,?_⟩
    exact nativeDispatchRoot_rightJump_ip targetBound skipIp

/-- If the root selects an empty left subtree, its relocated jump target is
    label 5 and the landed state executes the actual loaded `TEST AX, AX`. -/
theorem fullCompile_nativeEntry_dispatchRoot_emptyLeft_label5Test_step
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (leftEmpty : (List.range image.initialHeap.size |>.take
      (image.initialHeap.size/2)).length = 0)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target leftTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels 5 = .ok leftTarget ∧
      (((nativeDispatchAfterJump image target before).regs .ax).toNat <
          (BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat →
        ArchitectureCore.Step
          (nativeDispatchAfterRootBelowLeftJump image target leftTarget before)
          (RuntimeCore.execute false nativeLabel5TestInstruction 2
            (nativeDispatchAfterRootBelowLeftJump image target leftTarget before))) := by
  obtain ⟨target,_branchTarget,leftTarget,_rightTarget,rootFound,_branchFound,
      leftFound,_rightFound,leftPath,_rightPath⟩ :=
    fullCompile_nativeEntry_dispatchRoot_belowRight_paths
      compiled positive resources initial loaded
  have leftNil : (List.range image.initialHeap.size |>.take
      (image.initialHeap.size/2)) = [] :=
    List.eq_nil_of_length_eq_zero leftEmpty
  have leftLabel : Full.dispatchLabel
      (List.range image.initialHeap.size |>.take
        (image.initialHeap.size/2)) = 5 := by
    rw [leftNil]
    rfl
  rw [leftLabel] at leftFound
  obtain ⟨codeTarget,codeFound,bound,code⟩ :=
    fullCompile_nativeLabel5TestCode compiled
  have targetEq : codeTarget = leftTarget := by
    rw [leftFound] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have testEntry : NativeLabel5TestLoaded image
      (nativeEntryAfterCall image before) leftTarget :=
    nativeLabel5TestLoaded_of_code bound (by
      simpa [nativeLabel5TestBytes] using code) entry.nativeCode
  have testFinal : NativeLabel5TestLoaded image
      (nativeDispatchAfterRootBelowLeftJump image target leftTarget before)
      leftTarget :=
    testEntry.memory_frame
      (nativeDispatchAfterRootBelowLeftJump_memory image target leftTarget before)
  have csFinal :
      (nativeDispatchAfterRootBelowLeftJump image target leftTarget before).segments
          .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootBelowLeftJump_segments]
    exact entry.codeSegment
  refine ⟨target,leftTarget,rootFound,leftFound,?_⟩
  intro less
  obtain ⟨_equalSkip,_below,_leftJump,leftIp⟩ := leftPath less
  exact nativeLabel5_test_step testFinal csFinal leftIp

/-- If the root selects an empty right subtree, its relocated jump target is
    label 5 and the landed state executes the actual loaded `TEST AX, AX`. -/
theorem fullCompile_nativeEntry_dispatchRoot_emptyRight_label5Test_step
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (rightEmpty : (List.range image.initialHeap.size |>.drop
      (image.initialHeap.size/2+1)).length = 0)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ target rightTarget,
      lookupLabel image.labels (50000+image.initialHeap.size/2) = .ok target ∧
      lookupLabel image.labels 5 = .ok rightTarget ∧
      ((BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat <
          ((nativeDispatchAfterJump image target before).regs .ax).toNat →
        ArchitectureCore.Step
          (nativeDispatchAfterRootRightJump image target rightTarget before)
          (RuntimeCore.execute false nativeLabel5TestInstruction 2
            (nativeDispatchAfterRootRightJump image target rightTarget before))) := by
  obtain ⟨target,_branchTarget,_leftTarget,rightTarget,rootFound,_branchFound,
      _leftFound,rightFound,_leftPath,rightPath⟩ :=
    fullCompile_nativeEntry_dispatchRoot_belowRight_paths
      compiled positive resources initial loaded
  have rightNil : (List.range image.initialHeap.size |>.drop
      (image.initialHeap.size/2+1)) = [] :=
    List.eq_nil_of_length_eq_zero rightEmpty
  have rightLabel : Full.dispatchLabel
      (List.range image.initialHeap.size |>.drop
        (image.initialHeap.size/2+1)) = 5 := by
    rw [rightNil]
    rfl
  rw [rightLabel] at rightFound
  obtain ⟨codeTarget,codeFound,bound,code⟩ :=
    fullCompile_nativeLabel5TestCode compiled
  have targetEq : codeTarget = rightTarget := by
    rw [rightFound] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have testEntry : NativeLabel5TestLoaded image
      (nativeEntryAfterCall image before) rightTarget :=
    nativeLabel5TestLoaded_of_code bound (by
      simpa [nativeLabel5TestBytes] using code) entry.nativeCode
  have testFinal : NativeLabel5TestLoaded image
      (nativeDispatchAfterRootRightJump image target rightTarget before)
      rightTarget :=
    testEntry.memory_frame
      (nativeDispatchAfterRootRightJump_memory image target rightTarget before)
  have csFinal :
      (nativeDispatchAfterRootRightJump image target rightTarget before).segments
          .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootRightJump_segments]
    exact entry.codeSegment
  refine ⟨target,rightTarget,rootFound,rightFound,?_⟩
  intro greater
  obtain ⟨_equalSkip,_below,_skip,_rightJump,rightIp⟩ := rightPath greater
  exact nativeLabel5_test_step testFinal csFinal rightIp

/-- Whenever the selected root subtree is itself nonempty, the state reached
    by the proved root route immediately executes that child's compiler-emitted
    median comparison.  This is the first recursive refinement step and uses
    the generic `dispatchTree_head` interface above. -/
theorem fullCompile_nativeEntry_dispatchChild_cmp_steps
    {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (positive : 0 < image.initialHeap.size)
    (leftPositive : 0 < image.initialHeap.size/2)
    (rightPositive : 0 < (List.range image.initialHeap.size |>.drop
      (image.initialHeap.size/2+1)).length)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ∃ (target leftTarget rightTarget leftPivot rightPivot : Nat),
      Full.dispatchLabel
        (List.range image.initialHeap.size |>.take
          (image.initialHeap.size/2)) = 50000+leftPivot ∧
      Full.dispatchLabel
        (List.range image.initialHeap.size |>.drop
          (image.initialHeap.size/2+1)) = 50000+rightPivot ∧
      (((nativeDispatchAfterJump image target before).regs .ax).toNat <
          (BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat →
        ArchitectureCore.Step
          (nativeDispatchAfterRootBelowLeftJump image target leftTarget before)
          (RuntimeCore.execute false
            (nativeDispatchNodeCmpInstruction leftPivot) 3
            (nativeDispatchAfterRootBelowLeftJump image target leftTarget before))) ∧
      ((BitVec.ofNat 16 (nativeDispatchRootPointer image)).toNat <
          ((nativeDispatchAfterJump image target before).regs .ax).toNat →
        ArchitectureCore.Step
          (nativeDispatchAfterRootRightJump image target rightTarget before)
          (RuntimeCore.execute false
            (nativeDispatchNodeCmpInstruction rightPivot) 3
            (nativeDispatchAfterRootRightJump image target rightTarget before))) := by
  obtain ⟨target,branchTarget,leftTarget,rightTarget,_rootFound,_branchFound,
      leftFound,rightFound,leftPath,rightPath⟩ :=
    fullCompile_nativeEntry_dispatchRoot_belowRight_paths
      compiled positive resources initial loaded
  obtain ⟨leftPivot,leftCodeTarget,leftLabelEq,leftCodeFound,leftBound,leftCode⟩ :=
    fullCompile_nativeDispatchLeftChildCmpCode compiled positive leftPositive
  obtain ⟨rightPivot,rightCodeTarget,rightLabelEq,rightCodeFound,rightBound,
      rightCode⟩ :=
    fullCompile_nativeDispatchRightChildCmpCode compiled positive rightPositive
  have leftTargetEq : leftCodeTarget = leftTarget := by
    rw [leftLabelEq,leftCodeFound] at leftFound
    exact Except.ok.inj leftFound
  have rightTargetEq : rightCodeTarget = rightTarget := by
    rw [rightLabelEq,rightCodeFound] at rightFound
    exact Except.ok.inj rightFound
  subst leftCodeTarget
  subst rightCodeTarget
  have entry := fullCompile_fullImageEvalEntry compiled resources initial loaded
  have leftEntry : NativeDispatchNodeCmpLoaded image
      (nativeEntryAfterCall image before) leftPivot leftTarget :=
    nativeDispatchNodeCmpLoaded_of_code leftBound (by
      simpa [nativeDispatchNodeCmpBytes] using leftCode) entry.nativeCode
  have rightEntry : NativeDispatchNodeCmpLoaded image
      (nativeEntryAfterCall image before) rightPivot rightTarget :=
    nativeDispatchNodeCmpLoaded_of_code rightBound (by
      simpa [nativeDispatchNodeCmpBytes] using rightCode) entry.nativeCode
  have leftFinal : NativeDispatchNodeCmpLoaded image
      (nativeDispatchAfterRootBelowLeftJump image target leftTarget before)
      leftPivot leftTarget :=
    leftEntry.memory_frame
      (nativeDispatchAfterRootBelowLeftJump_memory image target leftTarget before)
  have rightFinal : NativeDispatchNodeCmpLoaded image
      (nativeDispatchAfterRootRightJump image target rightTarget before)
      rightPivot rightTarget :=
    rightEntry.memory_frame
      (nativeDispatchAfterRootRightJump_memory image target rightTarget before)
  have leftCs :
      (nativeDispatchAfterRootBelowLeftJump image target leftTarget before).segments
          .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootBelowLeftJump_segments]
    exact entry.codeSegment
  have rightCs :
      (nativeDispatchAfterRootRightJump image target rightTarget before).segments
          .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchAfterRootRightJump_segments]
    exact entry.codeSegment
  refine ⟨target,leftTarget,rightTarget,leftPivot,rightPivot,
    leftLabelEq,rightLabelEq,?_,?_⟩
  · intro less
    obtain ⟨_equalSkip,_below,_leftJump,leftIp⟩ := leftPath less
    exact nativeDispatchNode_cmp_step leftFinal leftCs leftIp
  · intro greater
    obtain ⟨_equalSkip,_below,_skip,_rightJump,rightIp⟩ := rightPath greater
    exact nativeDispatchNode_cmp_step rightFinal rightCs rightIp

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchJumpLoaded
#print axioms SlispCompiler.Correctness.nativeDispatchJump_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_dispatchJump_step
#print axioms SlispCompiler.Correctness.dispatchTree_range_head
#print axioms SlispCompiler.Correctness.buildNativeAssembly_dispatchRoot_prefix
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchRoot_cmp_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchRoot_cmp_equalBranch_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchRoot_belowRight_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchRootCmpCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchRootCmpEqualBranchCode
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_cmp_decode
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_cmp_step
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_equalBranch_decode
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_equalBranch_step
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_cmp_zero
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_cmp_carry
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_equalSkip_decode
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_equalSkip_step
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_equalJump_decode
#print axioms SlispCompiler.Correctness.nativeDispatchRoot_equalJump_step
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_dispatchRoot_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchJump_rootCmp_steps
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchRoot_equalBranch_steps
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchRoot_equalJump_paths
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchRoot_belowRight_paths
#print axioms SlispCompiler.Correctness.dispatchTree_head
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchLeftChild_cmp_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeDispatchRightChild_cmp_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchLeftChildCmpCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeDispatchRightChildCmpCode
#print axioms SlispCompiler.Correctness.nativeDispatchNode_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchChild_cmp_steps
#print axioms SlispCompiler.Correctness.assemble_nativeLabel5_test_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeLabel5TestCode
#print axioms SlispCompiler.Correctness.assemble_nativeLabel5_route_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeLabel5RouteCode
#print axioms SlispCompiler.Correctness.nativeLabel5_test_decode
#print axioms SlispCompiler.Correctness.nativeLabel5_test_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_emptyDispatch_label5Test_steps
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchRoot_emptyLeft_label5Test_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry_dispatchRoot_emptyRight_label5Test_step
