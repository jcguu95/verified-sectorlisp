import SlispCompiler.Correctness.FullNativeDispatchTree

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-! A recursive dispatch call needs more than the destination IP.  The code
bytes, code segment, and searched cell word must survive every internal
comparison and jump.  This is the reusable state contract between successive
applications of `nativeDispatchNode_route`. -/
structure NativeDispatchSearchInvariant (image : Image) (cell : Nat)
    (machine : State) : Prop where
  code : CodeBytesLoaded image machine
  cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment
  ax : machine.regs .ax = BitVec.ofNat 16 (32768+4*cell)

/-- The complete induction frame at the entry of one compiler dispatch
subtree.  Empty subtrees use `dispatchLabel [] = 5`; nonempty subtrees use the
median label emitted by `dispatchTree`. -/
def NativeDispatchSubtreeFrame (image : Image) (cell : Nat)
    (nodes : List Nat) (machine : State) : Prop :=
  NativeDispatchSearchInvariant image cell machine ∧
  ∃ target, lookupLabel image.labels (Full.dispatchLabel nodes) = .ok target ∧
    machine.ip = BitVec.ofNat 16 target

private theorem nativeDispatchRootEqualBranch_registers (machine : State) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).regs = machine.regs := by
  cases zero : machine.flags.zero <;>
    simp [nativeDispatchRootEqualBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,zero]

private theorem nativeDispatchNodeAfterCmp_registers (node : Nat)
    (machine : State) :
    (nativeDispatchNodeAfterCmp node machine).regs = machine.regs := by
  rfl

theorem nativeDispatchNodeAfterLeftJump_registers
    (node target leftTarget : Nat) (machine : State) :
    (nativeDispatchNodeAfterLeftJump node target leftTarget machine).regs =
      machine.regs := by
  rw [nativeDispatchNodeAfterLeftJump]
  change (RuntimeCore.execute false
    (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3
    (nativeDispatchNodeAfterBelowBranch node machine)).regs = machine.regs
  change (nativeDispatchNodeAfterBelowBranch node machine).regs = machine.regs
  rw [nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_registers]
  rw [nativeDispatchNodeAfterEqualSkip]
  change (nativeDispatchNodeAfterEqualBranch node machine).regs = machine.regs
  rw [nativeDispatchNodeAfterEqualBranch,
    nativeDispatchRootEqualBranch_registers,
    nativeDispatchNodeAfterCmp_registers]

theorem nativeDispatchNodeAfterRightJump_registers
    (node target rightTarget : Nat) (machine : State) :
    (nativeDispatchNodeAfterRightJump node target rightTarget machine).regs =
      machine.regs := by
  rw [nativeDispatchNodeAfterRightJump]
  change (nativeDispatchNodeAfterBelowSkip node machine).regs = machine.regs
  rw [nativeDispatchNodeAfterBelowSkip]
  change (nativeDispatchNodeAfterBelowBranch node machine).regs = machine.regs
  rw [nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_registers]
  rw [nativeDispatchNodeAfterEqualSkip]
  change (nativeDispatchNodeAfterEqualBranch node machine).regs = machine.regs
  rw [nativeDispatchNodeAfterEqualBranch,
    nativeDispatchRootEqualBranch_registers,
    nativeDispatchNodeAfterCmp_registers]

/-- A strict-less route lands at the assembler-resolved left child with every
recursive search invariant restored. -/
theorem nativeDispatchNodeAfterLeftJump_searchInvariant
    {image : Image} {cell node target leftTarget : Nat} {machine : State}
    (invariant : NativeDispatchSearchInvariant image cell machine) :
    NativeDispatchSearchInvariant image cell
      (nativeDispatchNodeAfterLeftJump node target leftTarget machine) := by
  refine ⟨?_,?_,?_⟩
  · intro i byte found
    rw [nativeDispatchNodeAfterLeftJump_memory]
    exact invariant.code i byte found
  · rw [nativeDispatchNodeAfterLeftJump_segments]
    exact invariant.cs
  · rw [nativeDispatchNodeAfterLeftJump_registers]
    exact invariant.ax

/-- A strict-greater route lands at the assembler-resolved right child with
the same recursive search invariant. -/
theorem nativeDispatchNodeAfterRightJump_searchInvariant
    {image : Image} {cell node target rightTarget : Nat} {machine : State}
    (invariant : NativeDispatchSearchInvariant image cell machine) :
    NativeDispatchSearchInvariant image cell
      (nativeDispatchNodeAfterRightJump node target rightTarget machine) := by
  refine ⟨?_,?_,?_⟩
  · intro i byte found
    rw [nativeDispatchNodeAfterRightJump_memory]
    exact invariant.code i byte found
  · rw [nativeDispatchNodeAfterRightJump_segments]
    exact invariant.cs
  · rw [nativeDispatchNodeAfterRightJump_registers]
    exact invariant.ax

/-- Source lookup at a valid compiler heap address is the array cell used to
construct that native dispatch label. -/
theorem imageHeap_lookup_source {image : Image} {cell : Nat}
    (bound : cell < image.initialHeap.size) :
    imageHeap image cell = some image.initialHeap[cell] := by
  simp [imageHeap, bound]

/-- The actual decoder-backed equal/below/right theorem, strengthened with the
state needed to invoke it again at either nonempty child.  Equality is tied to
the compiler heap lookup; strict routes preserve the recursive frame. -/
theorem nativeDispatchNode_route_recursiveFrame
    {image : Image} {cell node target branchTarget leftTarget rightTarget : Nat}
    {machine : State}
    (nodeBound : node < image.initialHeap.size)
    (invariant : NativeDispatchSearchInvariant image cell machine)
    (prefixLoaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (routeLoaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (ip : machine.ip = BitVec.ofNat 16 target)
    (targetBound : target+22 ≤ 65536) :
    (machine.regs .ax = BitVec.ofNat 16 (32768+4*node) →
      ArchitectureCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualJump node target branchTarget machine) ∧
      imageHeap image node = some image.initialHeap[node]) ∧
    ((machine.regs .ax).toNat <
        (BitVec.ofNat 16 (32768+4*node)).toNat →
      ArchitectureCore.Step (nativeDispatchNodeAfterBelowBranch node machine)
        (nativeDispatchNodeAfterLeftJump node target leftTarget machine) ∧
      NativeDispatchSearchInvariant image cell
        (nativeDispatchNodeAfterLeftJump node target leftTarget machine)) ∧
    ((BitVec.ofNat 16 (32768+4*node)).toNat <
        (machine.regs .ax).toNat →
      ArchitectureCore.Step (nativeDispatchNodeAfterBelowSkip node machine)
        (nativeDispatchNodeAfterRightJump node target rightTarget machine) ∧
      NativeDispatchSearchInvariant image cell
        (nativeDispatchNodeAfterRightJump node target rightTarget machine)) := by
  have routes := nativeDispatchNode_route prefixLoaded routeLoaded invariant.cs
    ip targetBound
  refine ⟨?_,?_,?_⟩
  · intro equal
    exact ⟨(routes.2.2.1 equal).1,imageHeap_lookup_source nodeBound⟩
  · intro less
    exact ⟨(routes.2.2.2.1 less).2.2.1,
      nativeDispatchNodeAfterLeftJump_searchInvariant invariant⟩
  · intro greater
    exact ⟨(routes.2.2.2.2 greater).2.2.2.1,
      nativeDispatchNodeAfterRightJump_searchInvariant invariant⟩

/-- One actual node route constructs the exact child induction frame selected
by its comparison.  This is the machine-state composition step needed by an
arbitrary-depth proof; it does not guess child addresses. -/
theorem nativeDispatchNode_route_subtreeFrames
    {image : Image} {cell node target branchTarget leftTarget rightTarget : Nat}
    {left right : List Nat} {machine : State}
    (invariant : NativeDispatchSearchInvariant image cell machine)
    (prefixLoaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (routeLoaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (leftFound : lookupLabel image.labels (Full.dispatchLabel left) =
      .ok leftTarget)
    (rightFound : lookupLabel image.labels (Full.dispatchLabel right) =
      .ok rightTarget)
    (ip : machine.ip = BitVec.ofNat 16 target)
    (targetBound : target+22 ≤ 65536) :
    ((machine.regs .ax).toNat <
        (BitVec.ofNat 16 (32768+4*node)).toNat →
      NativeDispatchSubtreeFrame image cell left
        (nativeDispatchNodeAfterLeftJump node target leftTarget machine)) ∧
    ((BitVec.ofNat 16 (32768+4*node)).toNat <
        (machine.regs .ax).toNat →
      NativeDispatchSubtreeFrame image cell right
        (nativeDispatchNodeAfterRightJump node target rightTarget machine)) := by
  have routes := nativeDispatchNode_route prefixLoaded routeLoaded invariant.cs
    ip targetBound
  constructor
  · intro less
    exact ⟨nativeDispatchNodeAfterLeftJump_searchInvariant invariant,
      ⟨leftTarget,leftFound,(routes.2.2.2.1 less).2.2.2⟩⟩
  · intro greater
    exact ⟨nativeDispatchNodeAfterRightJump_searchInvariant invariant,
      ⟨rightTarget,rightFound,(routes.2.2.2.2 greater).2.2.2.2⟩⟩

/-- Executable source meaning of the balanced dispatch tree.  Its recursion is
on arbitrary construction fuel and uses precisely the compiler's median,
`take`, and `drop`; this is not a finite-depth enumeration. -/
def dispatchSemanticSearch : Nat → List Nat → Nat → Option Nat
  | 0, _, _ => none
  | _+1, [], _ => none
  | fuel+1, nodes, cell =>
      let middle := nodes.length/2
      let pivot := nodes[middle]!
      if cell = pivot then some pivot
      else if cell < pivot then
        dispatchSemanticSearch fuel (nodes.take middle) cell
      else dispatchSemanticSearch fuel (nodes.drop (middle+1)) cell

@[simp] theorem dispatchSemanticSearch_empty (fuel cell : Nat) :
    dispatchSemanticSearch fuel [] cell = none := by
  cases fuel <;> rfl

theorem dispatchSemanticSearch_found_eq {fuel : Nat} {nodes : List Nat}
    {cell found : Nat}
    (selected : dispatchSemanticSearch fuel nodes cell = some found) :
    found = cell := by
  induction fuel generalizing nodes found with
  | zero => simp [dispatchSemanticSearch] at selected
  | succ fuel ih =>
    cases nodes with
    | nil => simp [dispatchSemanticSearch] at selected
    | cons head tail =>
      simp only [dispatchSemanticSearch] at selected
      split at selected
      next same =>
        injection selected with foundEq
        exact foundEq.symm.trans same.symm
      next different =>
        split at selected
        next less => exact ih selected
        next notLess => exact ih selected

/-- Once the recursive route reaches equality, its selected native label is
exactly the source heap lookup requested by AX. -/
theorem dispatchSemanticSearch_source_lookup {image : Image}
    {fuel : Nat} {nodes : List Nat} {cell found : Nat}
    (selected : dispatchSemanticSearch fuel nodes cell = some found)
    (bound : cell < image.initialHeap.size) :
    imageHeap image found = some image.initialHeap[cell] := by
  rw [dispatchSemanticSearch_found_eq selected]
  exact imageHeap_lookup_source bound

/-! ## Contextual compiler provenance

Unlike the member-level theorem, the following certificate keeps the exact
recursive `dispatchTree` occurrence.  Therefore its returned children are
definitionally the current subtree's `take` and `drop`, rather than unrelated
existential lists from another occurrence of the same node value. -/

theorem assemble_dispatchSubtree_head_node_code {image : Image}
    {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels)) :
    ∃ pivot left right leftCode rightCode target branchTarget leftTarget rightTarget,
      left = nodes.take (nodes.length/2) ∧
      nodes.drop (nodes.length/2) = pivot::right ∧
      Full.dispatchLabel nodes = 50000+pivot ∧
      Full.dispatchTree fuel left = .ok leftCode ∧
      Full.dispatchTree fuel right = .ok rightCode ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right) ++
        leftCode ++ (rightCode ++ outerAfter) ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right ++ leftCode) ++
        rightCode ++ outerAfter ∧
      lookupLabel image.labels (50000+pivot) = .ok target ∧
      lookupLabel image.labels (1000+pivot) = .ok branchTarget ∧
      lookupLabel image.labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel right) = .ok rightTarget ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 11 =
        ((nativeDispatchNodeCmpBytes pivot) ++
          [0x74,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes branchTarget (target+11)).map (BitVec.ofNat 8) ∧
      (image.code.drop ((target-image.layout.codeStart)+11)).take 11 =
        (nativeDispatchRootBelowRightBytes target leftTarget rightTarget).map
          (BitVec.ofNat 8) := by
  obtain ⟨pivot,left,right,leftCode,rightCode,labelEq,leftEq,split,
      leftTree,rightTree,subtreeEq⟩ := dispatchTree_head positive tree
  let after := leftCode ++ rightCode ++ outerAfter
  have subtreeNodeEq : subtreeCode =
      dispatchNodeHead pivot left right ++ leftCode ++ rightCode := by
    simpa [dispatchNodeHead] using subtreeEq
  have nodeShape : items = outerBefore ++
      dispatchNodeHead pivot left right ++ after := by
    rw [occurs,subtreeNodeEq]
    simp [after,List.append_assoc]
  have leftOccurs : items =
      (outerBefore ++ dispatchNodeHead pivot left right) ++
        leftCode ++ (rightCode ++ outerAfter) := by
    rw [nodeShape]
    simp [after,List.append_assoc]
  have rightOccurs : items =
      (outerBefore ++ dispatchNodeHead pivot left right ++ leftCode) ++
        rightCode ++ outerAfter := by
    rw [nodeShape]
    simp [after,List.append_assoc]
  have literalBranchShape : items = outerBefore ++
      .label (50000+pivot) ::
      .bytes ([0x3d] ++ wordBytes (32768+4*pivot)) ::
      .branch .equal (1000+pivot) ::
      ([.branch .below (Full.dispatchLabel left),
        .jump (Full.dispatchLabel right)] ++ after) := by
    simpa [dispatchNodeHead,cmpAx,List.append_assoc] using nodeShape
  obtain ⟨target,branchTarget,found,branchFound,bound,_position,
      _short,prefixCode⟩ :=
    assemble_label_literal_branch_prefix literalBranchShape assembled
  let beforeRoute := outerBefore ++
    [.label (50000+pivot),cmpAx (32768+4*pivot),
      .branch .equal (1000+pivot)]
  have routeShape : items = beforeRoute ++
      .branch .below (Full.dispatchLabel left) ::
      .jump (Full.dispatchLabel right) :: after := by
    simpa [beforeRoute,dispatchNodeHead,List.append_assoc] using nodeShape
  obtain ⟨leftTarget,rightTarget,leftFound,rightFound,routeCode⟩ :=
    assemble_branch_jump_bytes routeShape assembled
  have routeOffset : (beforeRoute.map Asm.size).sum =
      (target-image.layout.codeStart)+11 := by
    simp [beforeRoute,cmpAx,Asm.size,wordBytes]
    omega
  have leftNext : image.layout.codeStart+
      (beforeRoute.map Asm.size).sum+8 = target+19 := by
    rw [routeOffset]
    omega
  have rightNext : image.layout.codeStart+
      (beforeRoute.map Asm.size).sum+11 = target+22 := by
    rw [routeOffset]
    omega
  rw [leftNext,rightNext] at routeCode
  refine ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
    rightTarget,leftEq,split,labelEq,leftTree,rightTree,leftOccurs,rightOccurs,
    found,branchFound,leftFound,rightFound,bound,?_,?_⟩
  · simpa [nativeDispatchNodeCmpBytes,wordBytes,branchOpcode,
      relativeBytes] using prefixCode
  · rw [← routeOffset]
    simpa [nativeDispatchRootBelowRightBytes,branchOpcode] using routeCode

/-- The contextual assembly certificate plus loader code bytes yields exactly
the two loaded decoder contracts required by the recursive subtree frame. -/
theorem fullCompile_dispatchSubtree_head_loaded {image : Image}
    {machine : State} {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536)
    (loaded : CodeBytesLoaded image machine) :
    ∃ pivot left right leftCode rightCode target branchTarget leftTarget rightTarget,
      left = nodes.take (nodes.length/2) ∧
      nodes.drop (nodes.length/2) = pivot::right ∧
      Full.dispatchLabel nodes = 50000+pivot ∧
      Full.dispatchTree fuel left = .ok leftCode ∧
      Full.dispatchTree fuel right = .ok rightCode ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right) ++
        leftCode ++ (rightCode ++ outerAfter) ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right ++ leftCode) ++
        rightCode ++ outerAfter ∧
      lookupLabel image.labels (50000+pivot) = .ok target ∧
      lookupLabel image.labels (1000+pivot) = .ok branchTarget ∧
      lookupLabel image.labels (Full.dispatchLabel left) = .ok leftTarget ∧
      lookupLabel image.labels (Full.dispatchLabel right) = .ok rightTarget ∧
      target+22 ≤ 65536 ∧
      NativeDispatchNodePrefixLoaded image machine pivot target branchTarget ∧
      NativeDispatchRootBelowRightLoaded image machine
        target leftTarget rightTarget := by
  obtain ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
      rightTarget,leftEq,split,labelEq,leftTree,rightTree,leftOccurs,rightOccurs,
      found,branchFound,leftFound,rightFound,bound,prefixCode,routeCode⟩ :=
    assemble_dispatchSubtree_head_node_code positive tree occurs assembled
  have codeLength : (target-image.layout.codeStart)+22 ≤ image.code.length := by
    have lengthEq := congrArg List.length routeCode
    simp [nativeDispatchRootBelowRightBytes,relativeBytes,wordBytes]
      at lengthEq
    omega
  refine ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
    rightTarget,leftEq,split,labelEq,leftTree,rightTree,leftOccurs,rightOccurs,
    found,branchFound,leftFound,rightFound,?_,?_,?_⟩
  · omega
  · exact nativeDispatchNodePrefixLoaded_of_code bound (by
      simpa [nativeDispatchNodePrefixBytes] using prefixCode) loaded
  · exact nativeDispatchRootBelowRightLoaded_of_code bound routeCode loaded

/-! ## Arbitrary-depth machine composition

`NativeDispatchMachineClosure` is the smallest closure consumed by the
enclosing evaluator.  Every recursive edge carries real `ArchitectureCore`
steps.  The relation stops only at a source-cell native label or at the common
label-5 continuation; proving those evaluator bodies is a separate contract. -/

/-- Fuel/subtree-indexed reflexive-transitive closure of actual architecture
steps.  The indices retain the recursive compiler context while the witness
keeps the (data-dependent) instruction count existential. -/
def NativeDispatchMachineClosure (_image : Image) (_cell : Nat)
    (_fuel : Nat) (_nodes : List Nat) (machine terminal : State) : Prop :=
  ∃ count, ArchitectureCore.Steps count machine terminal

theorem NativeDispatchMachineClosure.of_steps {image : Image}
    {cell fuel count : Nat} {nodes : List Nat} {machine terminal : State}
    (steps : ArchitectureCore.Steps count machine terminal) :
    NativeDispatchMachineClosure image cell fuel nodes machine terminal :=
  ⟨count,steps⟩

private theorem architectureSteps_append {n m : Nat}
    {before middle after : State}
    (first : ArchitectureCore.Steps n before middle)
    (second : ArchitectureCore.Steps m middle after) :
    ArchitectureCore.Steps (n+m) before after := by
  induction first with
  | zero st => simpa using second
  | succ step tail ih =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ArchitectureCore.Steps.succ step (ih second)

/-- Recursive callers concatenate one contextual 3/5/6-step layer with an
arbitrary child closure without fixing the final instruction count. -/
theorem NativeDispatchMachineClosure.trans {image : Image}
    {cell fuel : Nat} {nodes : List Nat} {before middle after : State}
    {prefixCount : Nat}
    (prefixSteps : ArchitectureCore.Steps prefixCount before middle)
    (tail : NativeDispatchMachineClosure image cell fuel nodes middle after) :
    NativeDispatchMachineClosure image cell (fuel+1) nodes before after := by
  obtain ⟨tailCount,tailSteps⟩ := tail
  exact ⟨prefixCount+tailCount,
    architectureSteps_append prefixSteps tailSteps⟩

/-- The control-only dispatch tree preserves precisely the machine fields
needed to transport the typed Evlis tail through an arbitrary number of
balanced-tree nodes. -/
structure NativeDispatchControlFrame (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  sp : after.regs .sp = before.regs .sp

/-- An arbitrary-depth dispatch trace together with its control-only frame.
Unlike `NativeDispatchMachineClosure`, this relation is strong enough for
typed stack slots while retaining the existential instruction count. -/
structure NativeDispatchFramedClosure (image : Image) (cell fuel : Nat)
    (nodes : List Nat) (machine terminal : State) : Prop where
  closure : NativeDispatchMachineClosure image cell fuel nodes machine terminal
  frame : NativeDispatchControlFrame machine terminal

theorem NativeDispatchControlFrame.trans {before middle after : State}
    (first : NativeDispatchControlFrame before middle)
    (second : NativeDispatchControlFrame middle after) :
    NativeDispatchControlFrame before after := by
  exact ⟨second.memory.trans first.memory,
    second.segments.trans first.segments,second.sp.trans first.sp⟩

theorem NativeDispatchControlFrame.loadWord_sp_add {before after : State}
    (frame : NativeDispatchControlFrame before after) (delta : Word) :
    loadWord after .ss (after.regs .sp+delta) =
      loadWord before .ss (before.regs .sp+delta) := by
  change read16 after.memory
      (physical (after.segments .ss) (after.regs .sp+delta)) =
    read16 before.memory
      (physical (before.segments .ss) (before.regs .sp+delta))
  rw [frame.memory,frame.segments,frame.sp]

theorem NativeDispatchFramedClosure.of_steps {image : Image}
    {cell fuel count : Nat} {nodes : List Nat} {machine terminal : State}
    (steps : ArchitectureCore.Steps count machine terminal)
    (frame : NativeDispatchControlFrame machine terminal) :
    NativeDispatchFramedClosure image cell fuel nodes machine terminal :=
  ⟨NativeDispatchMachineClosure.of_steps steps,frame⟩

theorem NativeDispatchFramedClosure.trans {image : Image}
    {cell fuel : Nat} {parentNodes childNodes : List Nat}
    {before middle after : State}
    {prefixCount : Nat}
    (prefixSteps : ArchitectureCore.Steps prefixCount before middle)
    (prefixFrame : NativeDispatchControlFrame before middle)
    (tail : NativeDispatchFramedClosure image cell fuel childNodes middle after) :
    NativeDispatchFramedClosure image cell (fuel+1) parentNodes before after := by
  obtain ⟨tailCount,tailSteps⟩ := tail.closure
  exact ⟨⟨prefixCount+tailCount,
    architectureSteps_append prefixSteps tailSteps⟩,
    prefixFrame.trans tail.frame⟩

private theorem nativeDispatchNodeAfterEqualJump_registers
    (node target branchTarget : Nat) (machine : State) :
    (nativeDispatchNodeAfterEqualJump node target branchTarget machine).regs =
      machine.regs := by
  rw [nativeDispatchNodeAfterEqualJump]
  change (nativeDispatchNodeAfterEqualBranch node machine).regs = machine.regs
  rw [nativeDispatchNodeAfterEqualBranch,
    nativeDispatchRootEqualBranch_registers,
    nativeDispatchNodeAfterCmp_registers]

private theorem nativeDispatchNodeAfterEqualJump_controlFrame
    (node target branchTarget : Nat) (machine : State) :
    NativeDispatchControlFrame machine
      (nativeDispatchNodeAfterEqualJump node target branchTarget machine) := by
  refine ⟨?_,?_,?_⟩
  · rw [nativeDispatchNodeAfterEqualJump,nativeDispatchRoot_equalJump_memory,
      nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
      nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]
  · rw [nativeDispatchNodeAfterEqualJump,nativeDispatchRoot_equalJump_segments,
      nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_segments,
      nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_segments]
  · rw [nativeDispatchNodeAfterEqualJump_registers]

private theorem nativeDispatchNodeAfterLeftJump_controlFrame
    (node target leftTarget : Nat) (machine : State) :
    NativeDispatchControlFrame machine
      (nativeDispatchNodeAfterLeftJump node target leftTarget machine) := by
  exact ⟨nativeDispatchNodeAfterLeftJump_memory _ _ _ _,
    nativeDispatchNodeAfterLeftJump_segments _ _ _ _,by
      rw [nativeDispatchNodeAfterLeftJump_registers]⟩

private theorem nativeDispatchNodeAfterRightJump_controlFrame
    (node target rightTarget : Nat) (machine : State) :
    NativeDispatchControlFrame machine
      (nativeDispatchNodeAfterRightJump node target rightTarget machine) := by
  exact ⟨nativeDispatchNodeAfterRightJump_memory _ _ _ _,
    nativeDispatchNodeAfterRightJump_segments _ _ _ _,by
      rw [nativeDispatchNodeAfterRightJump_registers]⟩

/-- The two control points handed to the enclosing native evaluator.  A source
cell continues at its compiler-emitted label `1000+node`; a miss/atom/new cell
continues at common label 5. -/
def NativeDispatchEnclosingContinuation (image : Image) (machine : State) : Prop :=
  (∃ node target sourceCell,
    lookupLabel image.labels (1000+node) = .ok target ∧
    imageHeap image node = some sourceCell ∧
    machine.ip = BitVec.ofNat 16 target) ∨
  (∃ target, lookupLabel image.labels 5 = .ok target ∧
    machine.ip = BitVec.ofNat 16 target)

/-- First remaining totality contract.  To build a closure without receiving
the comparison choice as a premise, source membership and sortedness must show
that every non-pivot cell belongs to exactly the selected child. -/
def DispatchChildSelectionInvariant (nodes : List Nat) (cell : Nat) : Prop :=
  ∀ pivot left right,
    left = nodes.take (nodes.length/2) →
    nodes.drop (nodes.length/2) = pivot::right →
    cell ∈ nodes →
    cell = pivot ∨ (cell < pivot ∧ cell ∈ left) ∨
      (pivot < cell ∧ cell ∈ right)

/-- Every strictly increasing subtree has total median selection.  The proof
uses the actual `take`/pivot/`drop` decomposition and is independent of depth. -/
theorem dispatchChildSelection_of_pairwise {nodes : List Nat} {cell : Nat}
    (sorted : nodes.Pairwise (· < ·)) :
    DispatchChildSelectionInvariant nodes cell := by
  intro pivot left right leftEq split member
  have nodesEq : nodes = left ++ pivot::right := by
    calc
      nodes = nodes.take (nodes.length/2) ++
          nodes.drop (nodes.length/2) := (List.take_append_drop _ _).symm
      _ = left ++ pivot::right := by rw [← leftEq,split]
  rw [nodesEq,List.mem_append,List.mem_cons] at member
  rw [nodesEq] at sorted
  rcases member with leftMember | same | rightMember
  · exact Or.inr (Or.inl ⟨sorted.rel_of_mem_append leftMember (by simp),
      leftMember⟩)
  · exact Or.inl same
  · have tailSorted : (pivot::right).Pairwise (· < ·) :=
      (List.pairwise_append.mp sorted).2.1
    exact Or.inr (Or.inr ⟨List.rel_of_pairwise_cons tailSorted rightMember,
      rightMember⟩)

theorem dispatchChildSelection_range (count cell : Nat) :
    DispatchChildSelectionInvariant (List.range count) cell :=
  dispatchChildSelection_of_pairwise List.pairwise_lt_range

theorem dispatchChildSelection_initialHeap (image : Image) {cell : Nat}
    (valid : cell < image.initialHeap.size) :
    DispatchChildSelectionInvariant (List.range image.initialHeap.size) cell ∧
      cell ∈ List.range image.initialHeap.size := by
  exact ⟨dispatchChildSelection_range _ _,by simpa using valid⟩

/-- One arbitrary contextual subtree exposes all three actual machine
alternatives and recreates the exact child frames needed by the recursive
closure constructors. -/
theorem fullCompile_dispatchSubtree_machine_layer {image : Image}
    {cell : Nat} {machine : State}
    {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536)
    (nodesBound : ∀ node, node ∈ nodes → node < image.initialHeap.size)
    (frame : NativeDispatchSubtreeFrame image cell nodes machine) :
    ∃ pivot left right leftCode rightCode target branchTarget leftTarget rightTarget,
      left = nodes.take (nodes.length/2) ∧
      nodes.drop (nodes.length/2) = pivot::right ∧
      Full.dispatchTree fuel left = .ok leftCode ∧
      Full.dispatchTree fuel right = .ok rightCode ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right) ++
        leftCode ++ (rightCode ++ outerAfter) ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right ++ leftCode) ++
        rightCode ++ outerAfter ∧
      (machine.regs .ax = BitVec.ofNat 16 (32768+4*pivot) →
        ArchitectureCore.Steps 3 machine
          (nativeDispatchNodeAfterEqualJump pivot target branchTarget machine) ∧
        (∃ sourceCell, imageHeap image pivot = some sourceCell) ∧
        NativeDispatchEnclosingContinuation image
          (nativeDispatchNodeAfterEqualJump pivot target branchTarget machine)) ∧
      ((machine.regs .ax).toNat <
          (BitVec.ofNat 16 (32768+4*pivot)).toNat →
        ArchitectureCore.Steps 5 machine
          (nativeDispatchNodeAfterLeftJump pivot target leftTarget machine) ∧
        NativeDispatchSubtreeFrame image cell left
          (nativeDispatchNodeAfterLeftJump pivot target leftTarget machine)) ∧
      ((BitVec.ofNat 16 (32768+4*pivot)).toNat <
          (machine.regs .ax).toNat →
        ArchitectureCore.Steps 6 machine
          (nativeDispatchNodeAfterRightJump pivot target rightTarget machine) ∧
        NativeDispatchSubtreeFrame image cell right
          (nativeDispatchNodeAfterRightJump pivot target rightTarget machine)) := by
  obtain ⟨invariant,frameTarget,frameFound,frameIp⟩ := frame
  obtain ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
      rightTarget,leftEq,split,labelEq,leftTree,rightTree,leftOccurs,rightOccurs,
      found,branchFound,leftFound,rightFound,targetBound,prefixLoaded,
      routeLoaded⟩ := fullCompile_dispatchSubtree_head_loaded positive tree occurs
        assembled codeBound invariant.code
  have sameTarget : frameTarget = target := by
    rw [labelEq,found] at frameFound
    exact (Except.ok.inj frameFound).symm
  subst frameTarget
  have routes := nativeDispatchNode_route prefixLoaded routeLoaded invariant.cs
    frameIp targetBound
  have pivotMember : pivot ∈ nodes := by
    rw [← List.take_append_drop (nodes.length/2) nodes,split]
    simp
  have pivotBound := nodesBound pivot pivotMember
  refine ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
    rightTarget,leftEq,split,leftTree,rightTree,leftOccurs,rightOccurs,?_,?_,?_⟩
  · intro equal
    have lookup := imageHeap_lookup_source pivotBound
    refine ⟨.succ routes.1 (.succ routes.2.1
      (.succ (routes.2.2.1 equal).1 (.zero _))),
      ⟨image.initialHeap[pivot],lookup⟩,?_⟩
    exact Or.inl ⟨pivot,branchTarget,image.initialHeap[pivot],branchFound,
      lookup,(routes.2.2.1 equal).2⟩
  · intro less
    have childFrame := (nativeDispatchNode_route_subtreeFrames invariant
      prefixLoaded routeLoaded leftFound rightFound frameIp targetBound).1 less
    exact ⟨.succ routes.1 (.succ routes.2.1
      (.succ (routes.2.2.2.1 less).1
        (.succ (routes.2.2.2.1 less).2.1
          (.succ (routes.2.2.2.1 less).2.2.1 (.zero _))))),childFrame⟩
  · intro greater
    have childFrame := (nativeDispatchNode_route_subtreeFrames invariant
      prefixLoaded routeLoaded leftFound rightFound frameIp targetBound).2 greater
    exact ⟨.succ routes.1 (.succ routes.2.1
      (.succ (routes.2.2.2.2 greater).1
        (.succ (routes.2.2.2.2 greater).2.1
          (.succ (routes.2.2.2.2 greater).2.2.1
            (.succ (routes.2.2.2.2 greater).2.2.2.1 (.zero _)))))),childFrame⟩

/-- Total one-layer induction algebra for a valid sorted dispatch subtree.
Equality closes at the enclosing evaluator continuation.  A strict route
returns the exact child frame and a closure-lifting function, so an arbitrary
fuel induction can compose the child's data-dependent instruction count. -/
theorem fullCompile_dispatchSubtree_total_layer {image : Image}
    {cell : Nat} {machine : State}
    {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536)
    (nodesBound : ∀ node, node ∈ nodes → node < image.initialHeap.size)
    (wordBound : ∀ node, node ∈ nodes → 32768+4*node < 65536)
    (sorted : nodes.Pairwise (· < ·))
    (cellMember : cell ∈ nodes)
    (frame : NativeDispatchSubtreeFrame image cell nodes machine) :
    ∃ pivot left right leftCode rightCode,
      left = nodes.take (nodes.length/2) ∧
      nodes.drop (nodes.length/2) = pivot::right ∧
      Full.dispatchTree fuel left = .ok leftCode ∧
      Full.dispatchTree fuel right = .ok rightCode ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right) ++
        leftCode ++ (rightCode ++ outerAfter) ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right ++ leftCode) ++
        rightCode ++ outerAfter ∧
      ((∃ terminal,
          NativeDispatchMachineClosure image cell (fuel+1) nodes machine terminal ∧
          NativeDispatchEnclosingContinuation image terminal) ∨
       (∃ childMachine,
          cell ∈ left ∧
          NativeDispatchSubtreeFrame image cell left childMachine ∧
          ArchitectureCore.Steps 5 machine childMachine ∧
          ∀ terminal, NativeDispatchMachineClosure image cell fuel left
              childMachine terminal →
            NativeDispatchMachineClosure image cell (fuel+1) nodes
              machine terminal) ∨
       (∃ childMachine,
          cell ∈ right ∧
          NativeDispatchSubtreeFrame image cell right childMachine ∧
          ArchitectureCore.Steps 6 machine childMachine ∧
          ∀ terminal, NativeDispatchMachineClosure image cell fuel right
              childMachine terminal →
            NativeDispatchMachineClosure image cell (fuel+1) nodes
              machine terminal)) := by
  obtain ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
      rightTarget,leftEq,split,leftTree,rightTree,leftOccurs,rightOccurs,
      equalRoute,leftRoute,rightRoute⟩ :=
    fullCompile_dispatchSubtree_machine_layer positive tree occurs assembled
      codeBound nodesBound frame
  have pivotMember : pivot ∈ nodes := by
    rw [← List.take_append_drop (nodes.length/2) nodes,split]
    simp
  have choice := dispatchChildSelection_of_pairwise sorted pivot left right
    leftEq split cellMember
  refine ⟨pivot,left,right,leftCode,rightCode,leftEq,split,leftTree,rightTree,
    leftOccurs,rightOccurs,?_⟩
  rcases choice with same | ⟨less,leftMember⟩ | ⟨greater,rightMember⟩
  · have invariant := frame.1
    have equalWord : machine.regs .ax =
        BitVec.ofNat 16 (32768+4*pivot) := by
      rw [invariant.ax,same]
    obtain ⟨steps,_lookup,continuation⟩ := equalRoute equalWord
    exact Or.inl ⟨_,NativeDispatchMachineClosure.of_steps steps,continuation⟩
  · have invariant := frame.1
    have cellBound := wordBound cell cellMember
    have pivotBound := wordBound pivot pivotMember
    have lessWord : (machine.regs .ax).toNat <
        (BitVec.ofNat 16 (32768+4*pivot)).toNat := by
      rw [invariant.ax]
      simp [BitVec.toNat_ofNat]
      omega
    obtain ⟨steps,childFrame⟩ := leftRoute lessWord
    apply Or.inr
    apply Or.inl
    refine ⟨_,leftMember,childFrame,steps,?_⟩
    intro terminal tail
    exact NativeDispatchMachineClosure.trans steps tail
  · have invariant := frame.1
    have cellBound := wordBound cell cellMember
    have pivotBound := wordBound pivot pivotMember
    have greaterWord : (BitVec.ofNat 16 (32768+4*pivot)).toNat <
        (machine.regs .ax).toNat := by
      rw [invariant.ax]
      simp [BitVec.toNat_ofNat]
      omega
    obtain ⟨steps,childFrame⟩ := rightRoute greaterWord
    apply Or.inr
    apply Or.inr
    refine ⟨_,rightMember,childFrame,steps,?_⟩
    intro terminal tail
    exact NativeDispatchMachineClosure.trans steps tail

/-- Arbitrary-fuel outer induction.  Every valid member of a strictly
increasing compiler subtree reaches a finite actual machine continuation;
the total instruction count is existential and assembled from 3/5/6-step
layers, never bounded by a test depth. -/
theorem fullCompile_dispatchSubtree_total {image : Image}
    {cell : Nat} {machine : State}
    {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536)
    (nodesBound : ∀ node, node ∈ nodes → node < image.initialHeap.size)
    (wordBound : ∀ node, node ∈ nodes → 32768+4*node < 65536)
    (sorted : nodes.Pairwise (· < ·))
    (cellMember : cell ∈ nodes)
    (frame : NativeDispatchSubtreeFrame image cell nodes machine) :
    ∃ terminal,
      NativeDispatchMachineClosure image cell (fuel+1) nodes machine terminal ∧
      NativeDispatchEnclosingContinuation image terminal := by
  induction fuel generalizing nodes subtreeCode outerBefore outerAfter machine with
  | zero =>
      obtain ⟨pivot,left,right,leftCode,rightCode,leftEq,split,leftTree,rightTree,
          leftOccurs,rightOccurs,finished | descendedLeft | descendedRight⟩ :=
        fullCompile_dispatchSubtree_total_layer positive tree occurs assembled
          codeBound nodesBound wordBound sorted cellMember frame
      · exact finished
      · obtain ⟨childMachine,childMember,childFrame,steps,lift⟩ := descendedLeft
        have childNe : left ≠ [] := List.ne_nil_of_mem childMember
        simp [Full.dispatchTree] at leftTree
      · obtain ⟨childMachine,childMember,childFrame,steps,lift⟩ := descendedRight
        have childNe : right ≠ [] := List.ne_nil_of_mem childMember
        simp [Full.dispatchTree] at rightTree
  | succ fuel ih =>
      obtain ⟨pivot,left,right,leftCode,rightCode,leftEq,split,leftTree,rightTree,
          leftOccurs,rightOccurs,finished | descendedLeft | descendedRight⟩ :=
        fullCompile_dispatchSubtree_total_layer positive tree occurs assembled
          codeBound nodesBound wordBound sorted cellMember frame
      · exact finished
      · obtain ⟨childMachine,childMember,childFrame,steps,lift⟩ := descendedLeft
        have childPositive : 0 < left.length := List.length_pos_of_mem childMember
        have childSorted : left.Pairwise (· < ·) := by
          rw [leftEq]
          exact sorted.take
        have childNodesBound : ∀ node, node ∈ left →
            node < image.initialHeap.size := by
          intro node member
          exact nodesBound node (by
            apply List.mem_of_mem_take
            simpa [leftEq] using member)
        have childWordBound : ∀ node, node ∈ left →
            32768+4*node < 65536 := by
          intro node member
          exact wordBound node (by
            apply List.mem_of_mem_take
            simpa [leftEq] using member)
        obtain ⟨terminal,tail,continuation⟩ := ih childPositive leftTree
          leftOccurs childNodesBound childWordBound
          childSorted childMember childFrame
        exact ⟨terminal,lift terminal tail,continuation⟩
      · obtain ⟨childMachine,childMember,childFrame,steps,lift⟩ := descendedRight
        have childPositive : 0 < right.length := List.length_pos_of_mem childMember
        have nodesEq : nodes = left ++ pivot::right := by
          calc
            nodes = nodes.take (nodes.length/2) ++
                nodes.drop (nodes.length/2) := (List.take_append_drop _ _).symm
            _ = left ++ pivot::right := by rw [← leftEq,split]
        have childSorted : right.Pairwise (· < ·) := by
          rw [nodesEq] at sorted
          exact (List.pairwise_cons.mp
            (List.pairwise_append.mp sorted).2.1).2
        have childNodesBound : ∀ node, node ∈ right →
            node < image.initialHeap.size := by
          intro node member
          exact nodesBound node (by rw [nodesEq]; simp [member])
        have childWordBound : ∀ node, node ∈ right →
            32768+4*node < 65536 := by
          intro node member
          exact wordBound node (by rw [nodesEq]; simp [member])
        obtain ⟨terminal,tail,continuation⟩ := ih childPositive rightTree
          rightOccurs childNodesBound childWordBound
          childSorted childMember childFrame
        exact ⟨terminal,lift terminal tail,continuation⟩

/-- One arbitrary dispatch layer, strengthened with the memory/segment/SP
frame required by typed evaluator stack slots. -/
theorem fullCompile_dispatchSubtree_framed_layer {image : Image}
    {cell : Nat} {machine : State}
    {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536)
    (nodesBound : ∀ node, node ∈ nodes → node < image.initialHeap.size)
    (wordBound : ∀ node, node ∈ nodes → 32768+4*node < 65536)
    (sorted : nodes.Pairwise (· < ·))
    (cellMember : cell ∈ nodes)
    (frame : NativeDispatchSubtreeFrame image cell nodes machine) :
    ∃ pivot left right leftCode rightCode,
      left = nodes.take (nodes.length/2) ∧
      nodes.drop (nodes.length/2) = pivot::right ∧
      Full.dispatchTree fuel left = .ok leftCode ∧
      Full.dispatchTree fuel right = .ok rightCode ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right) ++
        leftCode ++ (rightCode ++ outerAfter) ∧
      items = (outerBefore ++ dispatchNodeHead pivot left right ++ leftCode) ++
        rightCode ++ outerAfter ∧
      ((∃ terminal,
          NativeDispatchFramedClosure image cell (fuel+1) nodes machine terminal ∧
          NativeDispatchEnclosingContinuation image terminal) ∨
       (∃ childMachine,
          cell ∈ left ∧
          NativeDispatchSubtreeFrame image cell left childMachine ∧
          ArchitectureCore.Steps 5 machine childMachine ∧
          NativeDispatchControlFrame machine childMachine ∧
          ∀ terminal, NativeDispatchFramedClosure image cell fuel left
              childMachine terminal →
            NativeDispatchFramedClosure image cell (fuel+1) nodes
              machine terminal) ∨
       (∃ childMachine,
          cell ∈ right ∧
          NativeDispatchSubtreeFrame image cell right childMachine ∧
          ArchitectureCore.Steps 6 machine childMachine ∧
          NativeDispatchControlFrame machine childMachine ∧
          ∀ terminal, NativeDispatchFramedClosure image cell fuel right
              childMachine terminal →
            NativeDispatchFramedClosure image cell (fuel+1) nodes
              machine terminal)) := by
  obtain ⟨pivot,left,right,leftCode,rightCode,target,branchTarget,leftTarget,
      rightTarget,leftEq,split,leftTree,rightTree,leftOccurs,rightOccurs,
      equalRoute,leftRoute,rightRoute⟩ :=
    fullCompile_dispatchSubtree_machine_layer positive tree occurs assembled
      codeBound nodesBound frame
  have pivotMember : pivot ∈ nodes := by
    rw [← List.take_append_drop (nodes.length/2) nodes,split]
    simp
  have choice := dispatchChildSelection_of_pairwise sorted pivot left right
    leftEq split cellMember
  refine ⟨pivot,left,right,leftCode,rightCode,leftEq,split,leftTree,rightTree,
    leftOccurs,rightOccurs,?_⟩
  rcases choice with same | ⟨less,leftMember⟩ | ⟨greater,rightMember⟩
  · have invariant := frame.1
    have equalWord : machine.regs .ax =
        BitVec.ofNat 16 (32768+4*pivot) := by
      rw [invariant.ax,same]
    obtain ⟨steps,_lookup,continuation⟩ := equalRoute equalWord
    exact Or.inl ⟨_,NativeDispatchFramedClosure.of_steps steps
      (nativeDispatchNodeAfterEqualJump_controlFrame _ _ _ _),continuation⟩
  · have invariant := frame.1
    have cellBound := wordBound cell cellMember
    have pivotBound := wordBound pivot pivotMember
    have lessWord : (machine.regs .ax).toNat <
        (BitVec.ofNat 16 (32768+4*pivot)).toNat := by
      rw [invariant.ax]
      simp [BitVec.toNat_ofNat]
      omega
    obtain ⟨steps,childFrame⟩ := leftRoute lessWord
    apply Or.inr
    apply Or.inl
    refine ⟨_,leftMember,childFrame,steps,
      nativeDispatchNodeAfterLeftJump_controlFrame _ _ _ _,?_⟩
    intro terminal tail
    exact NativeDispatchFramedClosure.trans steps
      (nativeDispatchNodeAfterLeftJump_controlFrame _ _ _ _) tail
  · have invariant := frame.1
    have cellBound := wordBound cell cellMember
    have pivotBound := wordBound pivot pivotMember
    have greaterWord : (BitVec.ofNat 16 (32768+4*pivot)).toNat <
        (machine.regs .ax).toNat := by
      rw [invariant.ax]
      simp [BitVec.toNat_ofNat]
      omega
    obtain ⟨steps,childFrame⟩ := rightRoute greaterWord
    apply Or.inr
    apply Or.inr
    refine ⟨_,rightMember,childFrame,steps,
      nativeDispatchNodeAfterRightJump_controlFrame _ _ _ _,?_⟩
    intro terminal tail
    exact NativeDispatchFramedClosure.trans steps
      (nativeDispatchNodeAfterRightJump_controlFrame _ _ _ _) tail

/-- Arbitrary-depth dispatch totality with a control frame.  The induction is
over compiler construction fuel and therefore is not a finite test bound. -/
theorem fullCompile_dispatchSubtree_total_framed {image : Image}
    {cell : Nat} {machine : State}
    {items subtreeCode outerBefore outerAfter : List Asm}
    {external : List (Nat × Nat)} {fuel : Nat} {nodes : List Nat}
    (positive : 0 < nodes.length)
    (tree : Full.dispatchTree (fuel+1) nodes = .ok subtreeCode)
    (occurs : items = outerBefore ++ subtreeCode ++ outerAfter)
    (assembled : assemble image.layout items external =
      .ok (image.code,image.labels))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536)
    (nodesBound : ∀ node, node ∈ nodes → node < image.initialHeap.size)
    (wordBound : ∀ node, node ∈ nodes → 32768+4*node < 65536)
    (sorted : nodes.Pairwise (· < ·))
    (cellMember : cell ∈ nodes)
    (frame : NativeDispatchSubtreeFrame image cell nodes machine) :
    ∃ terminal,
      NativeDispatchFramedClosure image cell (fuel+1) nodes machine terminal ∧
      NativeDispatchEnclosingContinuation image terminal := by
  induction fuel generalizing nodes subtreeCode outerBefore outerAfter machine with
  | zero =>
      obtain ⟨pivot,left,right,leftCode,rightCode,leftEq,split,leftTree,rightTree,
          leftOccurs,rightOccurs,finished | descendedLeft | descendedRight⟩ :=
        fullCompile_dispatchSubtree_framed_layer positive tree occurs assembled
          codeBound nodesBound wordBound sorted cellMember frame
      · exact finished
      · obtain ⟨childMachine,childMember,childFrame,steps,prefixFrame,lift⟩ :=
          descendedLeft
        have childNe : left ≠ [] := List.ne_nil_of_mem childMember
        simp [Full.dispatchTree] at leftTree
      · obtain ⟨childMachine,childMember,childFrame,steps,prefixFrame,lift⟩ :=
          descendedRight
        have childNe : right ≠ [] := List.ne_nil_of_mem childMember
        simp [Full.dispatchTree] at rightTree
  | succ fuel ih =>
      obtain ⟨pivot,left,right,leftCode,rightCode,leftEq,split,leftTree,rightTree,
          leftOccurs,rightOccurs,finished | descendedLeft | descendedRight⟩ :=
        fullCompile_dispatchSubtree_framed_layer positive tree occurs assembled
          codeBound nodesBound wordBound sorted cellMember frame
      · exact finished
      · obtain ⟨childMachine,childMember,childFrame,steps,prefixFrame,lift⟩ :=
          descendedLeft
        have childPositive : 0 < left.length := List.length_pos_of_mem childMember
        have childSorted : left.Pairwise (· < ·) := by
          rw [leftEq]
          exact sorted.take
        have childNodesBound : ∀ node, node ∈ left →
            node < image.initialHeap.size := by
          intro node member
          exact nodesBound node (by
            apply List.mem_of_mem_take
            simpa [leftEq] using member)
        have childWordBound : ∀ node, node ∈ left →
            32768+4*node < 65536 := by
          intro node member
          exact wordBound node (by
            apply List.mem_of_mem_take
            simpa [leftEq] using member)
        obtain ⟨terminal,tail,continuation⟩ := ih childPositive leftTree
          leftOccurs childNodesBound childWordBound childSorted childMember childFrame
        exact ⟨terminal,lift terminal tail,continuation⟩
      · obtain ⟨childMachine,childMember,childFrame,steps,prefixFrame,lift⟩ :=
          descendedRight
        have childPositive : 0 < right.length := List.length_pos_of_mem childMember
        have nodesEq : nodes = left ++ pivot::right := by
          calc
            nodes = nodes.take (nodes.length/2) ++ nodes.drop (nodes.length/2) :=
              (List.take_append_drop _ _).symm
            _ = left ++ pivot::right := by rw [← leftEq,split]
        have childSorted : right.Pairwise (· < ·) := by
          rw [nodesEq] at sorted
          exact (List.pairwise_cons.mp
            (List.pairwise_append.mp sorted).2.1).2
        have childNodesBound : ∀ node, node ∈ right →
            node < image.initialHeap.size := by
          intro node member
          exact nodesBound node (by rw [nodesEq]; simp [member])
        have childWordBound : ∀ node, node ∈ right →
            32768+4*node < 65536 := by
          intro node member
          exact wordBound node (by rw [nodesEq]; simp [member])
        obtain ⟨terminal,tail,continuation⟩ := ih childPositive rightTree
          rightOccurs childNodesBound childWordBound childSorted childMember childFrame
        exact ⟨terminal,lift terminal tail,continuation⟩

/-! ## First enclosing evaluator instructions -/

/-- The actual assembler resolves every bounded source-cell label at the
generated loop body and emits its first `PUSH SI` byte.  The accompanying
assembly occurrence retains the entire two-header-check body. -/
theorem assemble_nativeSourceCell_push_byte {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ head tail target,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel labels (1000+node) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 1 =
        [BitVec.ofNat 8 0x56] := by
  obtain ⟨head,tail,before,after,cell,shape⟩ :=
    buildNativeAssembly_sourceNode_prefix nodeBound built
  have literalShape : items = before ++
      .label (1000+node) :: .bytes [0x56] ::
      ([movReg .si .ax,load .ax .si,cmpAx (pointerWord head),
        .branch .notEqual (10000+node),load .ax .si 2,
        cmpAx (pointerWord tail),.branch .notEqual (10000+node),
        movImm .ax (32768+4*node),popReg .si] ++ after) := by
    simpa [nativeSourceCellHead,pushReg,registerCode,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  exact ⟨head,tail,target,cell,found,bound,code⟩

/-- The same actual source-cell label exposes the next `MOV SI, AX` bytes;
the assembler proof crosses the two distinct `Asm.bytes` nodes emitted by the
compiler rather than treating them as one source instruction. -/
theorem assemble_nativeSourceCell_push_mov_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ head tail target,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel labels (1000+node) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 3 =
        [0x56,0x89,0xc6].map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ :=
    buildNativeAssembly_sourceNode_prefix nodeBound built
  have literalsShape : items = before ++
      .label (1000+node) :: .bytes [0x56] :: .bytes [0x89,0xc6] ::
      ([load .ax .si,cmpAx (pointerWord head),
        .branch .notEqual (10000+node),load .ax .si 2,
        cmpAx (pointerWord tail),.branch .notEqual (10000+node),
        movImm .ax (32768+4*node),popReg .si] ++ after) := by
    simpa [nativeSourceCellHead,pushReg,movReg,registerCode,
      List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_two_literals_bytes literalsShape assembled
  exact ⟨head,tail,target,cell,found,bound,by simpa using code⟩

theorem assemble_nativeSourceCell_load_window {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ head tail target,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel labels (1000+node) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 7 =
        [0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ :=
    buildNativeAssembly_sourceNode_prefix nodeBound built
  have literalsShape : items = before ++
      .label (1000+node) :: .bytes [0x56] :: .bytes [0x89,0xc6] ::
      .bytes [0x8b,0x84,0,0] ::
      ([cmpAx (pointerWord head),.branch .notEqual (10000+node),
        load .ax .si 2,cmpAx (pointerWord tail),
        .branch .notEqual (10000+node),movImm .ax (32768+4*node),
        popReg .si] ++ after) := by
    simpa [nativeSourceCellHead,pushReg,movReg,load,registerCode,rmCode,
      wordBytes,List.append_assoc] using shape
  obtain ⟨target,found,bound,code⟩ :=
    assemble_label_three_literals_bytes literalsShape assembled
  exact ⟨head,tail,target,cell,found,bound,by simpa using code⟩

theorem assemble_nativeSourceCell_firstCmp_window {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ head tail target,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel labels (1000+node) = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 10 =
        ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
          wordBytes (pointerWord head)).map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ :=
    buildNativeAssembly_sourceNode_prefix nodeBound built
  have literalsShape : items = before ++
      .label (1000+node) :: .bytes [0x56] :: .bytes [0x89,0xc6] ::
      .bytes [0x8b,0x84,0,0] ::
      .bytes ([0x3d] ++ wordBytes (pointerWord head)) ::
      ([.branch .notEqual (10000+node),load .ax .si 2,
        cmpAx (pointerWord tail),.branch .notEqual (10000+node),
        movImm .ax (32768+4*node),popReg .si] ++ after) := by
    simpa [nativeSourceCellHead,pushReg,movReg,load,cmpAx,registerCode,
      rmCode,wordBytes,List.append_assoc] using shape
  obtain ⟨target,found,bound,position,code⟩ :=
    assemble_label_four_literals_bytes literalsShape assembled
  exact ⟨head,tail,target,cell,found,bound,by simpa [wordBytes] using code⟩

theorem assemble_nativeSourceCell_reject_window {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ head tail target reject,
      source.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel labels (1000+node) = .ok target ∧
      lookupLabel labels (10000+node) = .ok reject ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 18 =
        ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
          wordBytes (pointerWord head) ++ [0x75,3,0xe9,3,0,0xe9] ++
          relativeBytes reject (target+18)).map (BitVec.ofNat 8) := by
  obtain ⟨head,tail,before,after,cell,shape⟩ :=
    buildNativeAssembly_sourceNode_prefix nodeBound built
  have literalsShape : items = before ++
      .label (1000+node) :: .bytes [0x56] :: .bytes [0x89,0xc6] ::
      .bytes [0x8b,0x84,0,0] ::
      .bytes ([0x3d] ++ wordBytes (pointerWord head)) ::
      ([.branch .notEqual (10000+node),load .ax .si 2,
        cmpAx (pointerWord tail),.branch .notEqual (10000+node),
        movImm .ax (32768+4*node),popReg .si] ++ after) := by
    simpa [nativeSourceCellHead,pushReg,movReg,load,cmpAx,registerCode,
      rmCode,wordBytes,List.append_assoc] using shape
  obtain ⟨target,found,bound,position,cmpCode⟩ :=
    assemble_label_four_literals_bytes literalsShape assembled
  let branchBefore := before ++ [.label (1000+node),.bytes [0x56],
    .bytes [0x89,0xc6],.bytes [0x8b,0x84,0,0]]
  have branchShape : items = branchBefore ++
      .bytes ([0x3d] ++ wordBytes (pointerWord head)) ::
      .branch .notEqual (10000+node) ::
      ([load .ax .si 2,cmpAx (pointerWord tail),
        .branch .notEqual (10000+node),movImm .ax (32768+4*node),
        popReg .si] ++ after) := by
    rw [literalsShape]
    simp [branchBefore,List.append_assoc]
  obtain ⟨cmpTarget,reject,foundReject,cmpPosition,shortCode,branchCode⟩ :=
    assemble_literal_branch_prefix branchShape assembled
  have cmpTargetEq : cmpTarget = target+7 := by
    rw [cmpPosition,position]
    simp [branchBefore,Asm.size]
    omega
  subst cmpTarget
  have prefix7 := congrArg (fun code : List Byte => code.take 7) cmpCode
  have first7 : (bytes.drop (target-layout.codeStart)).take 7 =
      [0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8) := by
    simpa [List.take_take,wordBytes] using prefix7
  have dropEq : (bytes.drop (target-layout.codeStart)).drop 7 =
      bytes.drop ((target+7)-layout.codeStart) := by
    rw [List.drop_drop]
    congr 2
    omega
  refine ⟨head,tail,target,reject,cell,found,foundReject,bound,?_⟩
  rw [show 18=7+11 by omega,List.take_add,first7,dropEq]
  have branchCode' :
      (bytes.drop ((target+7)-layout.codeStart)).take 11 =
        (([0x3d] ++ wordBytes (pointerWord head)) ++
          [0x75,3,0xe9,3,0,0xe9] ++
          relativeBytes reject (target+18)).map (BitVec.ofNat 8) := by
    have branchOffset : layout.codeStart+(branchBefore.map Asm.size).sum =
        target+7 := by
      rw [position]
      simp [branchBefore,Asm.size]
      omega
    have cmpLength : ([0x3d] ++ wordBytes (pointerWord head)).length = 3 := by
      simp [wordBytes]
    have nextEq : target+7+3+8 = target+18 := by omega
    rw [branchOffset,cmpLength,nextEq] at branchCode
    simpa [branchOpcode] using branchCode
  rw [branchCode']
  simp [List.map_append,List.append_assoc]

/-- The reject label generated for every bounded source cell resolves to the
actual three-byte `MOV AX, 0x8000+4*node` instruction. -/
theorem assemble_nativeSourceCell_reject_target {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ reject,
      lookupLabel labels (10000+node) = .ok reject ∧
      layout.codeStart ≤ reject ∧
      (bytes.drop (reject-layout.codeStart)).take 3 =
        ([0xb8] ++ wordBytes (32768+4*node)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_sourceNode_reject_prefix nodeBound built
  have literalShape : items = before ++
      .label (10000+node) ::
      .bytes ([0xb8] ++ wordBytes (32768+4*node)) ::
      ([popReg .si,.jump 5] ++ after) := by
    simpa [movImm,registerCode,List.append_assoc] using shape
  obtain ⟨reject,found,bound,code⟩ :=
    assemble_label_literal_bytes literalShape assembled
  exact ⟨reject,found,bound,by simpa [wordBytes] using code⟩

/-- Every bounded source-cell reject label contains its complete seven-byte
tail: the node pointer, the saved-SI restore, and the assembler-relocated jump
to the common evaluator continuation at label 5. -/
theorem assemble_nativeSourceCell_reject_tail {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {node : Nat}
    (nodeBound : node < source.initialHeap.size)
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ reject label5,
      lookupLabel labels (10000+node) = .ok reject ∧
      lookupLabel labels 5 = .ok label5 ∧
      layout.codeStart ≤ reject ∧
      (bytes.drop (reject-layout.codeStart)).take 7 =
        (([0xb8] ++ wordBytes (32768+4*node) ++ [0x5e,0xe9]) ++
          relativeBytes label5 (reject+7)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_sourceNode_reject_prefix nodeBound built
  let movBytes := [0xb8] ++ wordBytes (32768+4*node)
  have literalShape : items = before ++
      .label (10000+node) :: .bytes movBytes ::
      (.bytes [0x5e] :: .jump 5 :: after) := by
    simpa [movBytes,movImm,popReg,registerCode,List.append_assoc] using shape
  obtain ⟨reject,rejectFound,rejectBound,movCode⟩ :=
    assemble_label_literal_bytes literalShape assembled
  have labelShape : items = before ++ .label (10000+node) ::
      (.bytes movBytes :: .bytes [0x5e] :: .jump 5 :: after) := by
    simpa [List.append_assoc] using literalShape
  have rejectPosition := assemble_split_label_lookup labelShape assembled
  have rejectEq : reject =
      layout.codeStart+(before.map Asm.size).sum := by
    rw [rejectFound] at rejectPosition
    exact Except.ok.inj rejectPosition
  let popBefore := before ++ [.label (10000+node),.bytes movBytes]
  have tailShape : items = popBefore ++
      .bytes [0x5e] :: .jump 5 :: after := by
    simpa [popBefore,List.append_assoc] using literalShape
  obtain ⟨popTarget,label5,label5Found,popPosition,tailCode⟩ :=
    assemble_literal_jump_prefix tailShape assembled
  have popEq : popTarget = reject+3 := by
    rw [popPosition,rejectEq]
    simp [popBefore,Asm.size,movBytes,wordBytes,Nat.add_assoc]
  refine ⟨reject,label5,rejectFound,label5Found,rejectBound,?_⟩
  rw [show 7=3+4 by omega,List.take_add]
  have movLength : movBytes.length = 3 := by
    simp [movBytes,wordBytes]
  have first :
      (bytes.drop (reject-layout.codeStart)).take 3 =
        movBytes.map (BitVec.ofNat 8) := by
    simpa [movLength] using movCode
  rw [first,List.drop_drop]
  have dropEq : reject-layout.codeStart+3 =
      (reject+3)-layout.codeStart := by omega
  rw [dropEq]
  have tail :
      (bytes.drop ((reject+3)-layout.codeStart)).take 4 =
        ([0x5e,0xe9] ++ relativeBytes label5 (reject+7)).map
          (BitVec.ofNat 8) := by
    rw [popEq] at tailCode
    simpa [relativeBytes,List.append_assoc] using tailCode
  rw [tail]
  simp [movBytes,List.map_append,List.append_assoc]

/-- The first missing source-cell body contract, stated at the compiler byte
layer.  Once this provenance is proved for the heap-generation loop, the
existing decoder can execute the actual `PUSH SI` at every `1000+node`
continuation. -/
def NativeSourceCellPushCodeProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ target,
      lookupLabel image.labels (1000+node) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 1 =
        [BitVec.ofNat 8 0x56]

def NativeSourceCellPushMovCodeProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ target,
      lookupLabel image.labels (1000+node) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 3 =
        [0x56,0x89,0xc6].map (BitVec.ofNat 8)

/-- Exact first remaining contract after the proved MOV: the compiler's next
`LOAD AX,[SI]` is a third, separate literal block.  Proving this uniformly
requires extending the adjacent-literal assembler bridge from two blocks to
three; no bounded-node enumeration is hidden in this statement. -/
def NativeSourceCellLoadWindowProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ target,
      lookupLabel image.labels (1000+node) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 7 =
        [0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8)

/-- First exact remaining contract after LOAD: extend the proven three-block
window through the node-dependent `CMP AX, head` fourth literal. -/
def NativeSourceCellFirstCmpWindowProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ target head tail,
      image.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel image.labels (1000+node) = .ok target ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 10 =
        ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
          wordBytes (pointerWord head)).map (BitVec.ofNat 8)

/-- Exact first remaining relocation contract after the proved head CMP.  It
joins four literal blocks to the following eight-byte NOT-EQUAL branch and
its resolved reject label. -/
def NativeSourceCellRejectWindowProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ target reject head tail,
      image.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel image.labels (1000+node) = .ok target ∧
      lookupLabel image.labels (10000+node) = .ok reject ∧
      image.layout.codeStart ≤ target ∧
      (image.code.drop (target-image.layout.codeStart)).take 18 =
        ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
          wordBytes (pointerWord head) ++ [0x75,3,0xe9,3,0,0xe9] ++
          relativeBytes reject (target+18)).map (BitVec.ofNat 8)

/-- First remaining target-body contract after the proved taken jump: the
resolved reject label starts with `MOV AX, 0x8000+4*node`. -/
def NativeSourceCellRejectTargetCodeProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ reject,
      lookupLabel image.labels (10000+node) = .ok reject ∧
      image.layout.codeStart ≤ reject ∧
      (image.code.drop (reject-image.layout.codeStart)).take 3 =
        ([0xb8] ++ wordBytes (32768+4*node)).map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellPushCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellPushCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellPushCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_push_byte]

theorem fullCompile_nativeSourceCellPushCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeSourceCellPushCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellPushCode_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellPushMovCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellPushMovCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellPushMovCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_push_mov_bytes]

theorem fullCompile_nativeSourceCellPushMovCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeSourceCellPushMovCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellPushMovCode_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellLoadWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellLoadWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellLoadWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_load_window]

theorem fullCompile_nativeSourceCellLoadWindow {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeSourceCellLoadWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellLoadWindow_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellFirstCmpWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellFirstCmpWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellFirstCmpWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_firstCmp_window]

theorem fullCompile_nativeSourceCellFirstCmpWindow {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeSourceCellFirstCmpWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellFirstCmpWindow_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellRejectWindow_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellRejectWindowProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellRejectWindowProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_reject_window]

theorem fullCompile_nativeSourceCellRejectWindow {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeSourceCellRejectWindowProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellRejectWindow_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellRejectTargetCode_satisfies
    (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellRejectTargetCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellRejectTargetCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_reject_target]

theorem fullCompile_nativeSourceCellRejectTargetCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeSourceCellRejectTargetCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellRejectTargetCode_satisfies source) compiled

def NativeSourceCellPushLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
    (BitVec.ofNat 16 target)) = BitVec.ofNat 8 0x56

theorem nativeSourceCellPushLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 1 =
      [BitVec.ofNat 8 0x56])
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellPushLoaded image machine target := by
  have selected := congrArg (fun bytes : List Byte => bytes[0]?) code
  simp only [List.getElem?_take,show 0 < 1 by omega,if_pos,List.getElem?_drop]
    at selected
  have memoryByte := loaded (target-image.layout.codeStart)
    (BitVec.ofNat 8 0x56) (by simpa using selected)
  have address : image.layout.codeStart+
      (target-image.layout.codeStart) = target := by omega
  unfold NativeSourceCellPushLoaded
  simpa [address] using memoryByte

def nativeSourceCellPushInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.push (.reg .si))))

theorem nativeSourceCell_push_decode (suffix : List Nat) :
    ArchitectureCore.decode (0x56::suffix) =
      some (.base nativeSourceCellPushInstruction,1) := by
  cases suffix <;> rfl

theorem fetch_nativeSourceCellPush {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellPushLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    (fetch machine).take 1 = [0x56] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 1 = [0] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  unfold NativeSourceCellPushLoaded at loaded
  simp only [BitVec.add_zero,loaded]
  simp [BitVec.toNat_ofNat]

theorem nativeSourceCell_push_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellPushLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeSourceCellPushInstruction 1 machine) := by
  have fetched := fetch_nativeSourceCellPush loaded cs ip
  have decoded := nativeSourceCell_push_decode ((fetch machine).drop 1)
  have complete : 0x56 :: (fetch machine).drop 1 = fetch machine := by
    calc
      0x56 :: (fetch machine).drop 1 =
          (fetch machine).take 1 ++ (fetch machine).drop 1 := by simp [fetched]
      _ = fetch machine := List.take_append_drop 1 (fetch machine)
  rw [complete] at decoded
  exact ⟨.base nativeSourceCellPushInstruction,1,decoded,
    .base false nativeSourceCellPushInstruction 1 machine⟩

def nativeSourceCellAfterPush (machine : State) : State :=
  RuntimeCore.execute false nativeSourceCellPushInstruction 1 machine

/-- Native source-cell code is physically above the stack region used by the
real-mode evaluator.  This local separation lemma keeps the source-cell route
independent of the fresh-GC continuation. -/
theorem nativeSourceCellCode_stack_apart {image : Image} {st : State}
    {offset : Word}
    (executionSegment : image.executionSegment = 0x2000)
    (ss : st.segments .ss = 0x7c0)
    (upper : offset.toNat+1 < 32768) {i : Nat} (iBound : i < 65536) :
    physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 i) ≠
        physical (st.segments .ss) offset ∧
    physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 i) ≠
        physical (st.segments .ss) offset+1 := by
  have code : (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 i)).toNat = 131072+i := by
    rw [executionSegment,
      physical_ofNat_no_wrap (segment := 0x2000) (offset := i)
        (by decide) iBound (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 131072+i < 1048576)]
  have stack : (physical (st.segments .ss) offset).toNat =
      31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have stackBound :
      (physical (st.segments .ss) offset).toNat+1 < 1048576 := by
    rw [stack]
    omega
  have next := address_next_toNat stackBound
  constructor
  · intro equal
    have := congrArg BitVec.toNat equal
    rw [code,stack] at this
    omega
  · intro equal
    have := congrArg BitVec.toNat equal
    rw [code,next,stack] at this
    omega

theorem CodeBytesLoaded.nativeSourceCell_stack_store {text : String}
    {image : Image} {st : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image st) {offset value : Word}
    (ss : st.segments .ss = 0x7c0) (upper : offset.toNat+1 < 32768) :
    CodeBytesLoaded image (storeWord st .ss offset value) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro i byte selected
  have iBound : image.layout.codeStart+i < 65536 :=
    codeOffset_lt addresses.codeBound selected
  have apart := nativeSourceCellCode_stack_apart
    addresses.executionSegment ss upper iBound
  rw [stack_store_byte_frame apart.1 apart.2]
  exact loaded i byte selected

/-- The full-image stack separation contract needed to fetch the instruction
after the real PUSH store. -/
theorem nativeSourceCellAfterPush_code {text : String} {image : Image}
    {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768) :
    CodeBytesLoaded image (nativeSourceCellAfterPush machine) := by
  let pushBefore := setReg (setIp machine (machine.ip+1)) .sp
    (machine.regs .sp-2)
  have beforeLoaded : CodeBytesLoaded image pushBefore := by
    intro i byte selected
    change machine.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact loaded i byte selected
  have beforeSs : pushBefore.segments .ss = BitVec.ofNat 16 0x7c0 := by
    change machine.segments .ss = BitVec.ofNat 16 0x7c0
    exact ss
  have stored := CodeBytesLoaded.nativeSourceCell_stack_store compiled
    beforeLoaded (offset := machine.regs .sp-2)
      (value := machine.regs .si) beforeSs stackUpper
  simpa [nativeSourceCellAfterPush,nativeSourceCellPushInstruction,pushBefore,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,readOperand,setIp,setReg] using stored

def NativeSourceCellMovLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte, ([0x89,0xc6].map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+1+i))) = byte

theorem nativeSourceCellMovLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 3 =
      [0x56,0x89,0xc6].map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellMovLoaded image machine target := by
  intro i byte selected
  have inside : i < 2 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa using this
  have same := congrArg (fun bytes : List Byte => bytes[1+i]?) code
  have prefixBound : 1+i < 3 := by omega
  simp only [List.getElem?_take,prefixBound,if_pos,List.getElem?_drop] at same
  have selectedPrefix :
      ([0x56,0x89,0xc6].map (BitVec.ofNat 8))[1+i]? = some byte := by
    have alternatives : i = 0 ∨ i = 1 := by omega
    rcases alternatives with rfl | rfl <;> simp_all
  rw [selectedPrefix] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+(1+i)) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+(1+i)) = target+1+i := by omega
  simpa [address] using memoryByte

def nativeSourceCellMovInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.mov (.reg .si) (.reg .ax))))

theorem nativeSourceCell_mov_decode (suffix : List Nat) :
    ArchitectureCore.decode (0x89::0xc6::suffix) =
      some (.base nativeSourceCellMovInstruction,2) := by
  rfl

theorem fetch_nativeSourceCellMov {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellMovLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+1)) :
    (fetch machine).take 2 = [0x89,0xc6] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+1) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+1+i) := by
    simpa using BitVec.ofNat_add_ofNat (target+1) i
  rw [address 0,address 1]
  have byte0 := loaded 0 (BitVec.ofNat 8 0x89) (by decide)
  have byte1 := loaded 1 (BitVec.ofNat 8 0xc6) (by decide)
  rw [byte0,byte1]
  simp [BitVec.toNat_ofNat]

theorem nativeSourceCell_mov_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellMovLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+1)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeSourceCellMovInstruction 2 machine) := by
  have fetched := fetch_nativeSourceCellMov loaded cs ip
  have decoded := nativeSourceCell_mov_decode ((fetch machine).drop 2)
  have complete : 0x89 :: 0xc6 :: (fetch machine).drop 2 = fetch machine := by
    calc
      0x89 :: 0xc6 :: (fetch machine).drop 2 =
          (fetch machine).take 2 ++ (fetch machine).drop 2 := by simp [fetched]
      _ = fetch machine := List.take_append_drop 2 (fetch machine)
  rw [complete] at decoded
  exact ⟨.base nativeSourceCellMovInstruction,2,decoded,
    .base false nativeSourceCellMovInstruction 2 machine⟩

def NativeSourceCellLoadLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte, ([0x8b,0x84,0,0].map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+3+i))) = byte

theorem nativeSourceCellLoadLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 7 =
      [0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellLoadLoaded image machine target := by
  intro i byte selected
  have inside : i < 4 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa using this
  have same := congrArg (fun bytes : List Byte => bytes[3+i]?) code
  have prefixBound : 3+i < 7 := by omega
  simp only [List.getElem?_take,prefixBound,if_pos,List.getElem?_drop] at same
  have selectedPrefix :
      ([0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8))[3+i]? =
        some byte := by
    have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases alternatives with rfl | rfl | rfl | rfl <;> simp_all
  rw [selectedPrefix] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+(3+i)) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+(3+i)) = target+3+i := by omega
  simpa [address] using memoryByte

def nativeSourceCellLoadInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.mov (.reg .ax)
    (.memory ⟨some .si,none,0,.ds⟩))))

theorem nativeSourceCell_load_decode (suffix : List Nat) :
    ArchitectureCore.decode (0x8b::0x84::0::0::suffix) =
      some (.base nativeSourceCellLoadInstruction,4) := by
  rfl

theorem fetch_nativeSourceCellLoad {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellLoadLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    (fetch machine).take 4 = [0x8b,0x84,0,0] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 4 = [0,1,2,3] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+3) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+3+i) := by
    simpa using BitVec.ofNat_add_ofNat (target+3) i
  rw [address 0,address 1,address 2,address 3]
  have byte0 := loaded 0 (BitVec.ofNat 8 0x8b) (by decide)
  have byte1 := loaded 1 (BitVec.ofNat 8 0x84) (by decide)
  have byte2 := loaded 2 (BitVec.ofNat 8 0) (by decide)
  have byte3 := loaded 3 (BitVec.ofNat 8 0) (by decide)
  rw [byte0,byte1,byte2,byte3]
  simp [BitVec.toNat_ofNat]

theorem nativeSourceCell_load_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellLoadLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeSourceCellLoadInstruction 4 machine) := by
  have fetched := fetch_nativeSourceCellLoad loaded cs ip
  have decoded := nativeSourceCell_load_decode ((fetch machine).drop 4)
  have complete : 0x8b :: 0x84 :: 0 :: 0 :: (fetch machine).drop 4 =
      fetch machine := by
    calc
      0x8b :: 0x84 :: 0 :: 0 :: (fetch machine).drop 4 =
          (fetch machine).take 4 ++ (fetch machine).drop 4 := by simp [fetched]
      _ = fetch machine := List.take_append_drop 4 (fetch machine)
  rw [complete] at decoded
  exact ⟨.base nativeSourceCellLoadInstruction,4,decoded,
    .base false nativeSourceCellLoadInstruction 4 machine⟩

def nativeSourceCellCmpBytes (head : Ptr) : List Nat :=
  [0x3d] ++ wordBytes (pointerWord head)

def NativeSourceCellCmpLoaded (image : Image) (machine : State)
    (target : Nat) (head : Ptr) : Prop :=
  ∀ i byte, ((nativeSourceCellCmpBytes head).map (BitVec.ofNat 8))[i]? =
      some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+7+i))) = byte

theorem nativeSourceCellCmpLoaded_of_code {image : Image} {machine : State}
    {target : Nat} {head : Ptr}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 10 =
      ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
        wordBytes (pointerWord head)).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellCmpLoaded image machine target head := by
  intro i byte selected
  have inside : i < 3 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeSourceCellCmpBytes,wordBytes] using this
  have same := congrArg (fun bytes : List Byte => bytes[7+i]?) code
  have prefixBound : 7+i < 10 := by omega
  simp only [List.getElem?_take,prefixBound,if_pos,List.getElem?_drop] at same
  have selectedPrefix :
      (([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
        wordBytes (pointerWord head)).map (BitVec.ofNat 8))[7+i]? =
          some byte := by
    have alternatives : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases alternatives with rfl | rfl | rfl <;>
      simp_all [nativeSourceCellCmpBytes,wordBytes]
  rw [selectedPrefix] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+(7+i)) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+(7+i)) = target+7+i := by omega
  simpa [address] using memoryByte

def nativeSourceCellCmpInstruction (head : Ptr) : RuntimeCore.Instruction :=
  .compareWordImmediate .ax (BitVec.ofNat 16 (pointerWord head))

theorem nativeSourceCell_cmp_decode (head : Ptr) (suffix : List Nat) :
    ArchitectureCore.decode (nativeSourceCellCmpBytes head ++ suffix) =
      some (.base (nativeSourceCellCmpInstruction head),3) := by
  let pointer := pointerWord head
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

theorem fetch_nativeSourceCellCmp {image : Image} {machine : State}
    {target : Nat} {head : Ptr}
    (loaded : NativeSourceCellCmpLoaded image machine target head)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    (fetch machine).take 3 = nativeSourceCellCmpBytes head := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+7) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+7+i) := by
    simpa using BitVec.ofNat_add_ofNat (target+7) i
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0x3d) (by
    simp [nativeSourceCellCmpBytes,wordBytes])
  have b1 := loaded 1
    (BitVec.ofNat 8 ((pointerWord head)%256)) (by
      simp [nativeSourceCellCmpBytes,wordBytes])
  have b2 := loaded 2
    (BitVec.ofNat 8 ((pointerWord head)/256%256)) (by
      simp [nativeSourceCellCmpBytes,wordBytes])
  rw [b0,b1,b2]
  simp [nativeSourceCellCmpBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeSourceCell_cmp_step {image : Image} {machine : State}
    {target : Nat} {head : Ptr}
    (loaded : NativeSourceCellCmpLoaded image machine target head)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (nativeSourceCellCmpInstruction head) 3
        machine) := by
  have fetched := fetch_nativeSourceCellCmp loaded cs ip
  have decoded := nativeSourceCell_cmp_decode head ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeSourceCellCmpInstruction head),3,decoded,
    .base false (nativeSourceCellCmpInstruction head) 3 machine⟩

def nativeSourceCellRejectBranchBytes (target reject : Nat) : List Nat :=
  [0x75,3,0xe9,3,0,0xe9] ++ relativeBytes reject (target+18)

def NativeSourceCellRejectBranchLoaded (image : Image) (machine : State)
    (target reject : Nat) : Prop :=
  ∀ i byte,
    ((nativeSourceCellRejectBranchBytes target reject).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+10+i))) = byte

theorem nativeSourceCellRejectBranchLoaded_of_code {image : Image}
    {machine : State} {target reject : Nat} {head : Ptr}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 18 =
      ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
        wordBytes (pointerWord head) ++ [0x75,3,0xe9,3,0,0xe9] ++
        relativeBytes reject (target+18)).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellRejectBranchLoaded image machine target reject := by
  intro i byte selected
  have inside : i < 8 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeSourceCellRejectBranchBytes,relativeBytes,wordBytes] using this
  have same := congrArg (fun bytes : List Byte => bytes[10+i]?) code
  have prefixBound : 10+i < 18 := by omega
  simp only [List.getElem?_take,prefixBound,if_pos,List.getElem?_drop] at same
  let prefixBytes := [0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
    wordBytes (pointerWord head)
  let branch := nativeSourceCellRejectBranchBytes target reject
  have prefixLength : (prefixBytes.map (BitVec.ofNat 8)).length = 10 := by
    simp [prefixBytes,wordBytes]
  have selectedPrefix :
      ((prefixBytes ++ branch).map (BitVec.ofNat 8))[10+i]? = some byte := by
    rw [List.map_append,List.getElem?_append_right]
    · simpa [prefixLength] using selected
    · simp [prefixLength]
  have fullEq :
      ([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d] ++
        wordBytes (pointerWord head) ++ [0x75,3,0xe9,3,0,0xe9] ++
        relativeBytes reject (target+18)) = prefixBytes ++ branch := by
    simp [prefixBytes,branch,nativeSourceCellRejectBranchBytes,List.append_assoc]
  rw [fullEq] at same
  rw [selectedPrefix] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+(10+i)) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+(10+i)) = target+10+i := by omega
  simpa [address] using memoryByte

def nativeSourceCellRejectBranchInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .notEqual (signedByte 0x03))))

theorem nativeSourceCell_rejectBranch_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x75,0x03] ++ suffix) =
      some (.base nativeSourceCellRejectBranchInstruction,2) := by
  rfl

theorem fetch_nativeSourceCellRejectBranch {image : Image} {machine : State}
    {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image machine target reject)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+10)) :
    (fetch machine).take 2 = [0x75,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+10) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+10+i) := by
    simpa using BitVec.ofNat_add_ofNat (target+10) i
  rw [address 0,address 1]
  have b0 := loaded 0 (BitVec.ofNat 8 0x75) (by
    simp [nativeSourceCellRejectBranchBytes])
  have b1 := loaded 1 (BitVec.ofNat 8 0x03) (by
    simp [nativeSourceCellRejectBranchBytes])
  rw [b0,b1]
  decide

theorem nativeSourceCell_rejectBranch_step {image : Image} {machine : State}
    {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image machine target reject)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+10)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeSourceCellRejectBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeSourceCellRejectBranch loaded cs ip
  have decoded := nativeSourceCell_rejectBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeSourceCellRejectBranchInstruction,2,decoded,
    .base false nativeSourceCellRejectBranchInstruction 2 machine⟩

theorem nativeSourceCell_rejectBranch_ip_of_not_zero {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+10))
    (zero : machine.flags.zero = false) :
    (RuntimeCore.execute false nativeSourceCellRejectBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+15) := by
  simp [nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,
    setIp,zero,ip,signedByte,BitVec.ofNat_add_ofNat]

theorem nativeSourceCell_rejectBranch_ip_of_zero {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+10))
    (zero : machine.flags.zero = true) :
    (RuntimeCore.execute false nativeSourceCellRejectBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+12) := by
  simp [nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,
    setIp,zero,ip,BitVec.ofNat_add_ofNat]

theorem NativeSourceCellRejectBranchLoaded.memory_frame {image : Image}
    {before after : State} {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image before target reject)
    (memory : after.memory = before.memory) :
    NativeSourceCellRejectBranchLoaded image after target reject := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

def nativeSourceCellRejectJumpInstruction (target reject : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (reject+65536-(target+18)))

theorem nativeSourceCell_rejectJump_decode (target reject : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes reject (target+18)) ++ suffix) =
        some (.base (nativeSourceCellRejectJumpInstruction target reject),3) := by
  simpa [nativeSourceCellRejectJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+15) reject suffix

theorem fetch_nativeSourceCellRejectJump {image : Image} {machine : State}
    {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image machine target reject)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    (fetch machine).take 3 = [0xe9] ++ relativeBytes reject (target+18) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+15) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+10+(5+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b0 := loaded 5 (BitVec.ofNat 8 0xe9) (by
    simp [nativeSourceCellRejectBranchBytes,relativeBytes,wordBytes])
  have b1 := loaded 6
    (BitVec.ofNat 8 ((reject+65536-(target+18))%256)) (by
      simp [nativeSourceCellRejectBranchBytes,relativeBytes,wordBytes])
  have b2 := loaded 7
    (BitVec.ofNat 8
      ((reject+65536-(target+18))%65536/256%256)) (by
      simp [nativeSourceCellRejectBranchBytes,relativeBytes,wordBytes])
  rw [b0,b1,b2]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeSourceCell_rejectJump_step {image : Image} {machine : State}
    {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image machine target reject)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeSourceCellRejectJumpInstruction target reject) 3 machine) := by
  have fetched := fetch_nativeSourceCellRejectJump loaded cs ip
  have decoded := nativeSourceCell_rejectJump_decode target reject
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeSourceCellRejectJumpInstruction target reject),3,
    decoded,.base false
      (nativeSourceCellRejectJumpInstruction target reject) 3 machine⟩

theorem nativeSourceCell_rejectJump_ip {machine : State}
    {target reject : Nat} (bound : target+18 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    (RuntimeCore.execute false
      (nativeSourceCellRejectJumpInstruction target reject) 3 machine).ip =
        BitVec.ofNat 16 reject := by
  exact resolvedRuntimePatch_execute_ip machine (target+15) reject
    (by omega) ip

def nativeSourceCellRejectTargetBytes (node : Nat) : List Nat :=
  [0xb8] ++ wordBytes (32768+4*node)

def NativeSourceCellRejectTargetLoaded (image : Image) (machine : State)
    (reject node : Nat) : Prop :=
  ∀ i byte,
    ((nativeSourceCellRejectTargetBytes node).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (reject+i))) = byte

theorem nativeSourceCellRejectTargetLoaded_of_code {image : Image}
    {machine : State} {reject node : Nat}
    (baseBound : image.layout.codeStart ≤ reject)
    (code : (image.code.drop (reject-image.layout.codeStart)).take 3 =
      (nativeSourceCellRejectTargetBytes node).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellRejectTargetLoaded image machine reject node := by
  intro i byte selected
  have inside : i < 3 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeSourceCellRejectTargetBytes,wordBytes] using this
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,inside,if_pos,List.getElem?_drop] at same
  rw [selected] at same
  have memoryByte := loaded ((reject-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((reject-image.layout.codeStart)+i) = reject+i := by omega
  simpa [address] using memoryByte

def nativeSourceCellRejectTargetInstruction (node : Nat) :
    RuntimeCore.Instruction :=
  .moveWordImmediate .ax (BitVec.ofNat 16 (32768+4*node))

theorem nativeSourceCell_rejectTarget_decode (node : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (nativeSourceCellRejectTargetBytes node ++ suffix) =
      some (.base (nativeSourceCellRejectTargetInstruction node),3) := by
  let pointer := 32768+4*node
  have pointerBytes : BitVec.ofNat 16
      (pointer%256+256*(pointer/256%256)) = BitVec.ofNat 16 pointer := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (0xb8::pointer%256::pointer/256%256::suffix) = none := by rfl
  change ArchitectureCore.decode
      (0xb8::pointer%256::pointer/256%256::suffix) =
    some (.base (.moveWordImmediate .ax (BitVec.ofNat 16 pointer)),3)
  simp [ArchitectureCore.decode,RuntimeCore.decode,logicNone,pointerBytes,
    regOfCode]

theorem fetch_nativeSourceCellRejectTarget {image : Image} {machine : State}
    {reject node : Nat}
    (loaded : NativeSourceCellRejectTargetLoaded image machine reject node)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 reject) :
    (fetch machine).take 3 = nativeSourceCellRejectTargetBytes node := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 reject + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (reject+i) := by
    simpa using BitVec.ofNat_add_ofNat reject i
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0xb8) (by
    simp [nativeSourceCellRejectTargetBytes,wordBytes])
  have b1 := loaded 1
    (BitVec.ofNat 8 ((32768+4*node)%256)) (by
      simp [nativeSourceCellRejectTargetBytes,wordBytes])
  have b2 := loaded 2
    (BitVec.ofNat 8 ((32768+4*node)/256%256)) (by
      simp [nativeSourceCellRejectTargetBytes,wordBytes])
  rw [b0,b1,b2]
  simp [nativeSourceCellRejectTargetBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeSourceCell_rejectTarget_step {image : Image} {machine : State}
    {reject node : Nat}
    (loaded : NativeSourceCellRejectTargetLoaded image machine reject node)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 reject) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeSourceCellRejectTargetInstruction node) 3 machine) := by
  have fetched := fetch_nativeSourceCellRejectTarget loaded cs ip
  have decoded := nativeSourceCell_rejectTarget_decode node
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeSourceCellRejectTargetInstruction node),3,decoded,
    .base false (nativeSourceCellRejectTargetInstruction node) 3 machine⟩

structure NativeSourceCellPushMovPost (image : Image) (before after : State)
    (target : Nat) : Prop where
  code : CodeBytesLoaded image after
  cs : after.segments .cs = before.segments .cs
  segments : after.segments = before.segments
  ip : after.ip = BitVec.ofNat 16 (target+3)
  ax : after.regs .ax = before.regs .ax
  si : after.regs .si = before.regs .ax
  sp : after.regs .sp = before.regs .sp-2
  savedSi : loadWord after .ss (after.regs .sp) = before.regs .si

structure NativeSourceCellPushMovLoadPost (image : Image)
    (before afterMov afterLoad : State) (target : Nat) : Prop where
  code : CodeBytesLoaded image afterLoad
  segments : afterLoad.segments = before.segments
  ip : afterLoad.ip = BitVec.ofNat 16 (target+7)
  ax : afterLoad.regs .ax = loadWord afterMov .ds (afterMov.regs .si)
  si : afterLoad.regs .si = before.regs .ax
  sp : afterLoad.regs .sp = before.regs .sp-2
  savedSi : loadWord afterLoad .ss (afterLoad.regs .sp) = before.regs .si

structure NativeSourceCellFirstCmpPost (image : Image)
    (before afterLoad afterCmp : State) (target : Nat) (head : Ptr) : Prop where
  code : CodeBytesLoaded image afterCmp
  segments : afterCmp.segments = before.segments
  ip : afterCmp.ip = BitVec.ofNat 16 (target+10)
  ax : afterCmp.regs .ax = afterLoad.regs .ax
  si : afterCmp.regs .si = before.regs .ax
  sp : afterCmp.regs .sp = before.regs .sp-2
  savedSi : loadWord afterCmp .ss (afterCmp.regs .sp) = before.regs .si
  flags : afterCmp.flags =
    aluFlags .cmp (afterLoad.regs .ax) (BitVec.ofNat 16 (pointerWord head))
      afterLoad.flags

structure NativeSourceCellRejectBranchPost (image : Image)
    (before afterCmp afterBranch : State) (target reject : Nat) : Prop where
  code : CodeBytesLoaded image afterBranch
  branchCode : NativeSourceCellRejectBranchLoaded image afterBranch target reject
  segments : afterBranch.segments = before.segments
  si : afterBranch.regs .si = before.regs .ax
  sp : afterBranch.regs .sp = before.regs .sp-2
  savedSi : loadWord afterBranch .ss (afterBranch.regs .sp) = before.regs .si
  flags : afterBranch.flags = afterCmp.flags
  taken : afterCmp.flags.zero = false →
    afterBranch.ip = BitVec.ofNat 16 (target+15)
  fallthrough : afterCmp.flags.zero = true →
    afterBranch.ip = BitVec.ofNat 16 (target+12)
  bound : target+18 ≤ 65536

/-- Two actual decoder steps from any bounded source-cell continuation.  The
post records precisely the state needed by the following `LOAD AX,[SI]`. -/
theorem fullCompile_sourceCellContinuation_push_mov_steps
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target after,
      lookupLabel image.labels (1000+node) = .ok target ∧
      ArchitectureCore.Steps 2 machine after ∧
      NativeSourceCellPushMovPost image machine after target := by
  obtain ⟨target,sourceCell,found,sourceLookup,ip⟩ := continuation
  obtain ⟨codeTarget,codeFound,bound,code⟩ :=
    fullCompile_nativeSourceCellPushMovCode compiled node nodeBound
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let pushed := nativeSourceCellAfterPush machine
  let after := RuntimeCore.execute false nativeSourceCellMovInstruction 2 pushed
  have pushLoaded : NativeSourceCellPushLoaded image machine target := by
    apply nativeSourceCellPushLoaded_of_code bound
    · have first := congrArg (fun bytes : List Byte => bytes.take 1) code
      simpa [List.take_take] using first
    · exact codeLoaded
  have pushStep : ArchitectureCore.Step machine pushed := by
    exact nativeSourceCell_push_step pushLoaded cs ip
  have pushedCode : CodeBytesLoaded image pushed := by
    exact nativeSourceCellAfterPush_code compiled codeLoaded ss stackUpper
  have pushedCs : pushed.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have pushedIp : pushed.ip = BitVec.ofNat 16 (target+1) := by
    change machine.ip + BitVec.ofNat 16 1 = BitVec.ofNat 16 (target+1)
    rw [ip]
    simpa using BitVec.ofNat_add_ofNat target 1
  have movLoaded := nativeSourceCellMovLoaded_of_code bound code pushedCode
  have movStep : ArchitectureCore.Step pushed after := by
    exact nativeSourceCell_mov_step movLoaded pushedCs pushedIp
  refine ⟨target,after,found,.succ pushStep (.succ movStep (.zero _)),?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i byte selected
    change pushed.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact pushedCode i byte selected
  · change pushed.segments .cs = machine.segments .cs
    rfl
  · change pushed.segments = machine.segments
    rfl
  · change pushed.ip + BitVec.ofNat 16 2 = BitVec.ofNat 16 (target+3)
    rw [pushedIp]
    simpa using BitVec.ofNat_add_ofNat (target+1) 2
  · change pushed.regs .ax = machine.regs .ax
    simp [pushed,nativeSourceCellAfterPush,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,readOperand,storeWord,setMemory,setIp,setReg]
  · change pushed.regs .ax = machine.regs .ax
    simp [pushed,nativeSourceCellAfterPush,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,readOperand,storeWord,setMemory,setIp,setReg]
  · change pushed.regs .sp = machine.regs .sp-2
    rfl
  · change loadWord pushed .ss (pushed.regs .sp) = machine.regs .si
    exact stack_store_here (st := machine)
      (offset := machine.regs .sp-2) (machine.regs .si)

/-- The first three actual instructions of every bounded source-cell body:
`PUSH SI; MOV SI,AX; MOV AX,[SI]`. -/
theorem fullCompile_sourceCellContinuation_push_mov_load_steps
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target afterMov afterLoad,
      lookupLabel image.labels (1000+node) = .ok target ∧
      ArchitectureCore.Steps 3 machine afterLoad ∧
      NativeSourceCellPushMovLoadPost image machine afterMov afterLoad target := by
  obtain ⟨target,afterMov,found,firstTwo,movPost⟩ :=
    fullCompile_sourceCellContinuation_push_mov_steps compiled nodeBound
      codeLoaded cs ss stackUpper continuation
  obtain ⟨codeTarget,codeFound,bound,code⟩ :=
    fullCompile_nativeSourceCellLoadWindow compiled node nodeBound
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let afterLoad := RuntimeCore.execute false nativeSourceCellLoadInstruction 4
    afterMov
  have loadLoaded := nativeSourceCellLoadLoaded_of_code bound code movPost.code
  have loadCs : afterMov.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [movPost.cs]
    exact cs
  have loadStep : ArchitectureCore.Step afterMov afterLoad :=
    nativeSourceCell_load_step loadLoaded loadCs movPost.ip
  have finalSteps : ArchitectureCore.Steps 3 machine afterLoad := by
    cases firstTwo with
    | succ first rest =>
      cases rest with
      | succ second done =>
        cases done
        exact .succ first (.succ second (.succ loadStep (.zero _)))
  refine ⟨target,afterMov,afterLoad,found,finalSteps,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i byte selected
    change afterMov.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact movPost.code i byte selected
  · change afterMov.segments = machine.segments
    exact movPost.segments
  · change afterMov.ip + BitVec.ofNat 16 4 = BitVec.ofNat 16 (target+7)
    rw [movPost.ip]
    simpa using BitVec.ofNat_add_ofNat (target+3) 4
  · change readOperand afterMov
      (.memory ⟨some .si,none,0,.ds⟩) =
        loadWord afterMov .ds (afterMov.regs .si)
    simp [readOperand,effectiveOffset]
  · change afterMov.regs .si = machine.regs .ax
    exact movPost.si
  · change afterMov.regs .sp = machine.regs .sp-2
    exact movPost.sp
  · change loadWord afterMov .ss (afterMov.regs .sp) = machine.regs .si
    exact movPost.savedSi

/-- The node-dependent first header comparison is the fourth actual
instruction in every bounded source-cell continuation. -/
theorem fullCompile_sourceCellContinuation_firstCmp_steps
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target head tail afterLoad afterCmp,
      image.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel image.labels (1000+node) = .ok target ∧
      ArchitectureCore.Steps 4 machine afterCmp ∧
      NativeSourceCellFirstCmpPost image machine afterLoad afterCmp target head := by
  obtain ⟨target,afterMov,afterLoad,found,firstThree,loadPost⟩ :=
    fullCompile_sourceCellContinuation_push_mov_load_steps compiled nodeBound
      codeLoaded cs ss stackUpper continuation
  obtain ⟨codeTarget,head,tail,cell,codeFound,bound,code⟩ :=
    fullCompile_nativeSourceCellFirstCmpWindow compiled node nodeBound
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  let afterCmp := RuntimeCore.execute false
    (nativeSourceCellCmpInstruction head) 3 afterLoad
  have cmpLoaded := nativeSourceCellCmpLoaded_of_code bound code loadPost.code
  have cmpCs : afterLoad.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [loadPost.segments]
    exact cs
  have cmpStep : ArchitectureCore.Step afterLoad afterCmp :=
    nativeSourceCell_cmp_step cmpLoaded cmpCs loadPost.ip
  have finalSteps : ArchitectureCore.Steps 4 machine afterCmp := by
    cases firstThree with
    | succ first rest =>
      cases rest with
      | succ second rest =>
        cases rest with
        | succ third done =>
          cases done
          exact .succ first (.succ second (.succ third
            (.succ cmpStep (.zero _))))
  refine ⟨target,head,tail,afterLoad,afterCmp,cell,found,finalSteps,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i byte selected
    change afterLoad.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact loadPost.code i byte selected
  · change afterLoad.segments = machine.segments
    exact loadPost.segments
  · change afterLoad.ip + BitVec.ofNat 16 3 = BitVec.ofNat 16 (target+10)
    rw [loadPost.ip]
    simpa using BitVec.ofNat_add_ofNat (target+7) 3
  · change afterLoad.regs .ax = afterLoad.regs .ax
    rfl
  · change afterLoad.regs .si = machine.regs .ax
    exact loadPost.si
  · change afterLoad.regs .sp = machine.regs .sp-2
    exact loadPost.sp
  · change loadWord afterLoad .ss (afterLoad.regs .sp) = machine.regs .si
    exact loadPost.savedSi
  · rfl

/-- The fifth actual instruction selects the mismatch route.  Its two IPs are
the assembler's near reject jump (`target+15`) and success skip (`target+12`). -/
theorem fullCompile_sourceCellContinuation_rejectBranch_steps
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target reject head tail afterCmp afterBranch,
      image.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel image.labels (1000+node) = .ok target ∧
      lookupLabel image.labels (10000+node) = .ok reject ∧
      ArchitectureCore.Steps 5 machine afterBranch ∧
      NativeSourceCellRejectBranchPost image machine afterCmp afterBranch
        target reject := by
  obtain ⟨target,head,tail,afterLoad,afterCmp,cell,found,firstFour,cmpPost⟩ :=
    fullCompile_sourceCellContinuation_firstCmp_steps compiled nodeBound
      codeLoaded cs ss stackUpper continuation
  obtain ⟨codeTarget,reject,codeHead,codeTail,codeCell,codeFound,
      rejectFound,bound,code⟩ :=
    fullCompile_nativeSourceCellRejectWindow compiled node nodeBound
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  rw [cell] at codeCell
  have pairEq : (head,tail) = (codeHead,codeTail) :=
    Option.some.inj codeCell
  have headEq : head = codeHead := congrArg Prod.fst pairEq
  have tailEq : tail = codeTail := congrArg Prod.snd pairEq
  subst codeHead
  subst codeTail
  let afterBranch := RuntimeCore.execute false
    nativeSourceCellRejectBranchInstruction 2 afterCmp
  have branchLoaded := nativeSourceCellRejectBranchLoaded_of_code bound code
    cmpPost.code
  have branchCs : afterCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [cmpPost.segments]
    exact cs
  have branchStep : ArchitectureCore.Step afterCmp afterBranch :=
    nativeSourceCell_rejectBranch_step branchLoaded branchCs cmpPost.ip
  have finalSteps : ArchitectureCore.Steps 5 machine afterBranch := by
    cases firstFour with
    | succ first rest =>
      cases rest with
      | succ second rest =>
        cases rest with
        | succ third rest =>
          cases rest with
          | succ fourth done =>
            cases done
            exact .succ first (.succ second (.succ third (.succ fourth
              (.succ branchStep (.zero _)))))
  have branchMemory : afterBranch.memory = afterCmp.memory := by
    cases zero : afterCmp.flags.zero <;>
      simp [afterBranch,nativeSourceCellRejectBranchInstruction,
        RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,conditionHolds,setIp,zero]
  have branchSegments : afterBranch.segments = afterCmp.segments := by
    cases zero : afterCmp.flags.zero <;>
      simp [afterBranch,nativeSourceCellRejectBranchInstruction,
        RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,conditionHolds,setIp,zero]
  have branchRegs : afterBranch.regs = afterCmp.regs := by
    cases zero : afterCmp.flags.zero <;>
      simp [afterBranch,nativeSourceCellRejectBranchInstruction,
        RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,conditionHolds,setIp,zero]
  have branchFlags : afterBranch.flags = afterCmp.flags := by
    cases zero : afterCmp.flags.zero <;>
      simp [afterBranch,nativeSourceCellRejectBranchInstruction,
        RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,conditionHolds,setIp,zero]
  have codeTakeLength :
      ((image.code.drop (target-image.layout.codeStart)).take 18).length = 18 := by
    rw [code]
    simp [relativeBytes,wordBytes]
  rw [List.length_take] at codeTakeLength
  have dropLong : 18 ≤
      (image.code.drop (target-image.layout.codeStart)).length := by omega
  rw [List.length_drop] at dropLong
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have targetBound : target+18 ≤ 65536 := by omega
  refine ⟨target,reject,head,tail,afterCmp,afterBranch,cell,found,rejectFound,
    finalSteps,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i byte selected
    rw [branchMemory]
    exact cmpPost.code i byte selected
  · exact branchLoaded.memory_frame branchMemory
  · rw [branchSegments]
    exact cmpPost.segments
  · rw [branchRegs]
    exact cmpPost.si
  · rw [branchRegs]
    exact cmpPost.sp
  · change read16 afterBranch.memory
      (physical (afterBranch.segments .ss) (afterBranch.regs .sp)) =
        machine.regs .si
    rw [branchMemory,branchSegments,branchRegs]
    exact cmpPost.savedSi
  · exact branchFlags
  · intro zero
    exact nativeSourceCell_rejectBranch_ip_of_not_zero cmpPost.ip zero
  · intro zero
    exact nativeSourceCell_rejectBranch_ip_of_zero cmpPost.ip zero
  · exact targetBound

theorem NativeSourceCellRejectBranchPost.taken_jump
    {image : Image} {before afterCmp afterBranch : State}
    {target reject : Nat}
    (post : NativeSourceCellRejectBranchPost image before afterCmp afterBranch
      target reject)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (zero : afterCmp.flags.zero = false) :
    ∃ afterJump,
      ArchitectureCore.Step afterBranch afterJump ∧
      afterJump.ip = BitVec.ofNat 16 reject ∧
      CodeBytesLoaded image afterJump := by
  let afterJump := RuntimeCore.execute false
    (nativeSourceCellRejectJumpInstruction target reject) 3 afterBranch
  have branchCs : afterBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [post.segments]
    exact cs
  have branchIp := post.taken zero
  have step : ArchitectureCore.Step afterBranch afterJump :=
    nativeSourceCell_rejectJump_step post.branchCode branchCs branchIp
  refine ⟨afterJump,step,nativeSourceCell_rejectJump_ip post.bound branchIp,?_⟩
  intro i byte selected
  change afterBranch.memory
    (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
  exact post.code i byte selected

/-- A taken mismatch route reaches the resolved reject label and immediately
executes its actual compiler-emitted `MOV AX, 0x8000+4*node`.  Besides the two
architecture steps, this records the frame needed by the enclosing evaluator. -/
theorem NativeSourceCellRejectBranchPost.taken_jump_rejectTarget_step
    {text : String} {image : Image} {before afterCmp afterBranch : State}
    {target reject node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (rejectFound : lookupLabel image.labels (10000+node) = .ok reject)
    (post : NativeSourceCellRejectBranchPost image before afterCmp afterBranch
      target reject)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (zero : afterCmp.flags.zero = false) :
    ∃ afterJump afterMov,
      ArchitectureCore.Step afterBranch afterJump ∧
      ArchitectureCore.Step afterJump afterMov ∧
      afterJump.ip = BitVec.ofNat 16 reject ∧
      afterMov.ip = BitVec.ofNat 16 (reject+3) ∧
      afterMov.regs .ax = BitVec.ofNat 16 (32768+4*node) ∧
      afterMov.regs .si = before.regs .ax ∧
      afterMov.regs .sp = before.regs .sp-2 ∧
      loadWord afterMov .ss (afterMov.regs .sp) = before.regs .si ∧
      afterMov.segments = before.segments ∧
      CodeBytesLoaded image afterMov := by
  let afterJump := RuntimeCore.execute false
    (nativeSourceCellRejectJumpInstruction target reject) 3 afterBranch
  have branchCs : afterBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [post.segments]
    exact cs
  have branchIp := post.taken zero
  have jumpStep : ArchitectureCore.Step afterBranch afterJump :=
    nativeSourceCell_rejectJump_step post.branchCode branchCs branchIp
  have jumpIp : afterJump.ip = BitVec.ofNat 16 reject :=
    nativeSourceCell_rejectJump_ip post.bound branchIp
  have jumpCode : CodeBytesLoaded image afterJump := by
    intro i byte selected
    change afterBranch.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact post.code i byte selected
  obtain ⟨codeReject,codeFound,bound,code⟩ :=
    fullCompile_nativeSourceCellRejectTargetCode compiled node nodeBound
  have rejectEq : codeReject = reject := by
    rw [rejectFound] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeReject
  have targetLoaded := nativeSourceCellRejectTargetLoaded_of_code bound
    (by simpa [nativeSourceCellRejectTargetBytes] using code) jumpCode
  have jumpSegments : afterJump.segments = before.segments := by
    change afterBranch.segments = before.segments
    exact post.segments
  have jumpCs : afterJump.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [jumpSegments]
    exact cs
  let afterMov := RuntimeCore.execute false
    (nativeSourceCellRejectTargetInstruction node) 3 afterJump
  have movStep : ArchitectureCore.Step afterJump afterMov :=
    nativeSourceCell_rejectTarget_step targetLoaded jumpCs jumpIp
  have movMemory : afterMov.memory = afterJump.memory := by
    rfl
  have movCode : CodeBytesLoaded image afterMov := by
    intro i byte selected
    rw [movMemory]
    exact jumpCode i byte selected
  refine ⟨afterJump,afterMov,jumpStep,movStep,jumpIp,?_,?_,?_,?_,?_,?_,movCode⟩
  · change afterJump.ip + BitVec.ofNat 16 3 = BitVec.ofNat 16 (reject+3)
    rw [jumpIp]
    simpa using BitVec.ofNat_add_ofNat reject 3
  · rfl
  · change afterJump.regs .si = before.regs .ax
    change afterBranch.regs .si = before.regs .ax
    exact post.si
  · change afterJump.regs .sp = before.regs .sp-2
    change afterBranch.regs .sp = before.regs .sp-2
    exact post.sp
  · change loadWord afterJump .ss (afterJump.regs .sp) = before.regs .si
    change loadWord afterBranch .ss (afterBranch.regs .sp) = before.regs .si
    exact post.savedSi
  · change afterJump.segments = before.segments
    exact jumpSegments

/-- Exact next control-flow obligation after the proved reject-target MOV.
The compiler emits `POP SI` and then relocates an unconditional jump to label
5; this contract isolates the remaining loaded-window bridge without bounding
or enumerating nodes. -/
def NativeSourceCellRejectTailCodeProvenance (image : Image) : Prop :=
  ∀ node, node < image.initialHeap.size →
    ∃ reject label5,
      lookupLabel image.labels (10000+node) = .ok reject ∧
      lookupLabel image.labels 5 = .ok label5 ∧
      image.layout.codeStart ≤ reject ∧
      (image.code.drop (reject-image.layout.codeStart)).take 7 =
        (([0xb8] ++ wordBytes (32768+4*node) ++ [0x5e,0xe9]) ++
          relativeBytes label5 (reject+7)).map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeSourceCellRejectTailCode_satisfies
    (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeSourceCellRejectTailCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeSourceCellRejectTailCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeSourceCell_reject_tail]

theorem fullCompile_nativeSourceCellRejectTailCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeSourceCellRejectTailCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_nativeSourceCellRejectTailCode_satisfies source) compiled

def nativeSourceCellRejectTailBytes (node label5 reject : Nat) : List Nat :=
  ([0xb8] ++ wordBytes (32768+4*node) ++ [0x5e,0xe9]) ++
    relativeBytes label5 (reject+7)

def NativeSourceCellRejectTailLoaded (image : Image) (machine : State)
    (reject node label5 : Nat) : Prop :=
  ∀ i byte,
    ((nativeSourceCellRejectTailBytes node label5 reject).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (reject+i))) = byte

theorem nativeSourceCellRejectTailLoaded_of_code {image : Image}
    {machine : State} {reject node label5 : Nat}
    (baseBound : image.layout.codeStart ≤ reject)
    (code : (image.code.drop (reject-image.layout.codeStart)).take 7 =
      (nativeSourceCellRejectTailBytes node label5 reject).map
        (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeSourceCellRejectTailLoaded image machine reject node label5 := by
  intro i byte selected
  have inside : i < 7 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes] using this
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,inside,if_pos,List.getElem?_drop] at same
  rw [selected] at same
  have memoryByte := loaded ((reject-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((reject-image.layout.codeStart)+i) = reject+i := by omega
  simpa [address] using memoryByte

def nativeSourceCellRejectPopInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.pop .si)))

theorem nativeSourceCell_rejectPop_decode (suffix : List Nat) :
    ArchitectureCore.decode (0x5e::suffix) =
      some (.base nativeSourceCellRejectPopInstruction,1) := by
  cases suffix <;> rfl

theorem fetch_nativeSourceCellRejectPop {image : Image} {machine : State}
    {reject node label5 : Nat}
    (loaded : NativeSourceCellRejectTailLoaded image machine reject node label5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (reject+3)) :
    (fetch machine).take 1 = [0x5e] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 1 = [0] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address : BitVec.ofNat 16 (reject+3) + BitVec.ofNat 16 0 =
      BitVec.ofNat 16 (reject+3) := by simp
  rw [address]
  have byte := loaded 3 (BitVec.ofNat 8 0x5e) (by
    simp [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes])
  rw [byte]
  simp [BitVec.toNat_ofNat]

theorem nativeSourceCell_rejectPop_step {image : Image} {machine : State}
    {reject node label5 : Nat}
    (loaded : NativeSourceCellRejectTailLoaded image machine reject node label5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (reject+3)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeSourceCellRejectPopInstruction 1
        machine) := by
  have fetched := fetch_nativeSourceCellRejectPop loaded cs ip
  have decoded := nativeSourceCell_rejectPop_decode ((fetch machine).drop 1)
  have complete : 0x5e :: (fetch machine).drop 1 = fetch machine := by
    calc
      0x5e :: (fetch machine).drop 1 =
          (fetch machine).take 1 ++ (fetch machine).drop 1 := by
            simp [fetched]
      _ = fetch machine := List.take_append_drop 1 (fetch machine)
  rw [complete] at decoded
  exact ⟨.base nativeSourceCellRejectPopInstruction,1,decoded,
    .base false nativeSourceCellRejectPopInstruction 1 machine⟩

def nativeSourceCellRejectTailJumpInstruction (reject label5 : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (label5+65536-(reject+7)))

theorem nativeSourceCell_rejectTailJump_decode (reject label5 : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes label5 (reject+7)) ++ suffix) =
      some (.base (nativeSourceCellRejectTailJumpInstruction reject label5),
        3) := by
  simpa [nativeSourceCellRejectTailJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (reject+4) label5 suffix

theorem fetch_nativeSourceCellRejectTailJump {image : Image}
    {machine : State} {reject node label5 : Nat}
    (loaded : NativeSourceCellRejectTailLoaded image machine reject node label5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (reject+4)) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes label5 (reject+7) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (reject+4) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (reject+(4+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b0 := loaded 4 (BitVec.ofNat 8 0xe9) (by
    simp [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes])
  have b1 := loaded 5
    (BitVec.ofNat 8 ((label5+65536-(reject+7))%256)) (by
      simp [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes])
  have b2 := loaded 6
    (BitVec.ofNat 8 ((label5+65536-(reject+7))%65536/256%256)) (by
      simp [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes])
  rw [b0,b1,b2]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeSourceCell_rejectTailJump_step {image : Image}
    {machine : State} {reject node label5 : Nat}
    (loaded : NativeSourceCellRejectTailLoaded image machine reject node label5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (reject+4)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeSourceCellRejectTailJumpInstruction reject label5) 3
        machine) := by
  have fetched := fetch_nativeSourceCellRejectTailJump loaded cs ip
  have decoded := nativeSourceCell_rejectTailJump_decode reject label5
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeSourceCellRejectTailJumpInstruction reject label5),3,
    decoded,.base false
      (nativeSourceCellRejectTailJumpInstruction reject label5) 3 machine⟩

theorem nativeSourceCell_rejectTailJump_ip {machine : State}
    {reject label5 : Nat} (bound : reject+7 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (reject+4)) :
    (RuntimeCore.execute false
      (nativeSourceCellRejectTailJumpInstruction reject label5) 3 machine).ip =
        BitVec.ofNat 16 label5 := by
  exact resolvedRuntimePatch_execute_ip machine (reject+4) label5
    (by omega) ip

def nativeLabel5EqualRouteBytes (target equalTarget : Nat) : List Nat :=
  [0x85,0xc0,0x74,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes equalTarget (target+10)

def nativeLabel5NotSignRouteBytes (target notSignTarget : Nat) : List Nat :=
  [0x79,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes notSignTarget (target+18) ++ [0xe9] ++
    relativeBytes 415 (target+21)

structure NativeLabel5RouteLoaded (image : Image) (machine : State)
    (target equalTarget notSignTarget : Nat) : Prop where
  equal : ∀ i byte,
    ((nativeLabel5EqualRouteBytes target equalTarget).map
        (BitVec.ofNat 8))[i]? = some byte →
      machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (target+i))) = byte
  notSign : ∀ i byte,
    ((nativeLabel5NotSignRouteBytes target notSignTarget).map
        (BitVec.ofNat 8))[i]? = some byte →
      machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (target+10+i))) = byte

theorem nativeLabel5RouteLoaded_of_code {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (equalCode :
      (image.code.drop (target-image.layout.codeStart)).take 10 =
        (nativeLabel5EqualRouteBytes target equalTarget).map (BitVec.ofNat 8))
    (notSignCode :
      (image.code.drop ((target-image.layout.codeStart)+10)).take 11 =
        (nativeLabel5NotSignRouteBytes target notSignTarget).map
          (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeLabel5RouteLoaded image machine target equalTarget notSignTarget := by
  constructor
  · intro i byte selected
    have bound : i < 10 := by
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      simpa [nativeLabel5EqualRouteBytes,relativeBytes,wordBytes] using inside
    have same := congrArg (fun bytes : List Byte => bytes[i]?) equalCode
    simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
    have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
    have address : image.layout.codeStart+
        ((target-image.layout.codeStart)+i) = target+i := by omega
    simpa [address] using memoryByte
  · intro i byte selected
    have bound : i < 11 := by
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      simpa [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes] using inside
    have same := congrArg (fun bytes : List Byte => bytes[i]?) notSignCode
    simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
    have memoryByte := loaded
      (((target-image.layout.codeStart)+10)+i) byte same
    have address : image.layout.codeStart+
        (((target-image.layout.codeStart)+10)+i) = target+10+i := by omega
    simpa [address] using memoryByte

theorem NativeLabel5RouteLoaded.memory_frame {image : Image}
    {before after : State} {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image before target equalTarget
      notSignTarget)
    (memory : after.memory = before.memory) :
    NativeLabel5RouteLoaded image after target equalTarget notSignTarget := by
  constructor
  · intro i byte selected
    rw [memory]
    exact loaded.equal i byte selected
  · intro i byte selected
    rw [memory]
    exact loaded.notSign i byte selected

def nativeLabel5NotSignBranchInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .notSign (signedByte 3))))

def nativeLabel5RuntimeJumpInstruction (target : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (415+65536-(target+21)))

theorem nativeLabel5_notSignBranch_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x79,0x03] ++ suffix) =
      some (.base nativeLabel5NotSignBranchInstruction,2) := by
  rfl

theorem nativeLabel5_runtimeJump_decode (target : Nat) (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes 415 (target+21)) ++ suffix) =
        some (.base (nativeLabel5RuntimeJumpInstruction target),3) := by
  simpa [nativeLabel5RuntimeJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+18) 415 suffix

theorem fetch_nativeLabel5_equalBranch {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+2)) :
    (fetch machine).take 2 = [0x74,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+2) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(2+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  have b2 := loaded.equal 2 (BitVec.ofNat 8 0x74) (by
    simp [nativeLabel5EqualRouteBytes])
  have b3 := loaded.equal 3 (BitVec.ofNat 8 0x03) (by
    simp [nativeLabel5EqualRouteBytes])
  rw [b2,b3]
  decide

theorem fetch_nativeLabel5_equalSkip {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+4) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(4+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b4 := loaded.equal 4 (BitVec.ofNat 8 0xe9) (by
    simp [nativeLabel5EqualRouteBytes])
  have b5 := loaded.equal 5 (BitVec.ofNat 8 0x03) (by
    simp [nativeLabel5EqualRouteBytes])
  have b6 := loaded.equal 6 (BitVec.ofNat 8 0x00) (by
    simp [nativeLabel5EqualRouteBytes])
  rw [b4,b5,b6]
  decide

theorem fetch_nativeLabel5_notSignBranch {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+10)) :
    (fetch machine).take 2 = [0x79,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+10) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(10+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  have b0 := loaded.notSign 0 (BitVec.ofNat 8 0x79) (by
    simp [nativeLabel5NotSignRouteBytes])
  have b1 := loaded.notSign 1 (BitVec.ofNat 8 0x03) (by
    simp [nativeLabel5NotSignRouteBytes])
  rw [b0,b1]
  decide

theorem fetch_nativeLabel5_notSignSkip {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+12) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(12+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b2 := loaded.notSign 2 (BitVec.ofNat 8 0xe9) (by
    simp [nativeLabel5NotSignRouteBytes])
  have b3 := loaded.notSign 3 (BitVec.ofNat 8 0x03) (by
    simp [nativeLabel5NotSignRouteBytes])
  have b4 := loaded.notSign 4 (BitVec.ofNat 8 0x00) (by
    simp [nativeLabel5NotSignRouteBytes])
  rw [b2,b3,b4]
  decide

theorem fetch_nativeLabel5_runtimeJump {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+18)) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes 415 (target+21) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+18) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(18+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b8 := loaded.notSign 8 (BitVec.ofNat 8 0xe9) (by
    simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes])
  have b9 := loaded.notSign 9
    (BitVec.ofNat 8 ((415+65536-(target+21))%256)) (by
      simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes])
  have b10 := loaded.notSign 10
    (BitVec.ofNat 8 (((415+65536-(target+21))%65536)/256%256)) (by
      simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes])
  rw [b8,b9,b10]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeLabel5_equalBranch_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+2)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeLabel5_equalBranch loaded cs ip
  have decoded := nativeDispatchRoot_equalBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualBranchInstruction,2,decoded,
    .base false nativeDispatchRootEqualBranchInstruction 2 machine⟩

theorem nativeLabel5_equalSkip_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
        machine) := by
  have fetched := fetch_nativeLabel5_equalSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualSkipInstruction,3,decoded,
    .base false nativeDispatchRootEqualSkipInstruction 3 machine⟩

theorem nativeLabel5_notSignBranch_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+10)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel5NotSignBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeLabel5_notSignBranch loaded cs ip
  have decoded := nativeLabel5_notSignBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeLabel5NotSignBranchInstruction,2,decoded,
    .base false nativeLabel5NotSignBranchInstruction 2 machine⟩

theorem nativeLabel5_notSignSkip_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
        machine) := by
  have fetched := fetch_nativeLabel5_notSignSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeDispatchRootEqualSkipInstruction,3,decoded,
    .base false nativeDispatchRootEqualSkipInstruction 3 machine⟩

theorem nativeLabel5_runtimeJump_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+18)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (nativeLabel5RuntimeJumpInstruction target) 3
        machine) := by
  have fetched := fetch_nativeLabel5_runtimeJump loaded cs ip
  have decoded := nativeLabel5_runtimeJump_decode target ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeLabel5RuntimeJumpInstruction target),3,decoded,
    .base false (nativeLabel5RuntimeJumpInstruction target) 3 machine⟩

theorem nativeLabel5_equalBranch_ip_of_not_zero {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+2))
    (zero : machine.flags.zero = false) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+4) := by
  rw [nativeDispatchRoot_equalBranch_ip,zero]
  simp [ip,BitVec.ofNat_add_ofNat]

theorem nativeLabel5_equalSkip_ip {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
      machine).ip = BitVec.ofNat 16 (target+10) := by
  simp [nativeDispatchRootEqualSkipInstruction,RuntimeCore.execute,setIp,ip,
    BitVec.ofNat_add_ofNat]

theorem nativeLabel5_notSignBranch_ip_of_sign {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+10))
    (sign : machine.flags.sign = true) :
    (RuntimeCore.execute false nativeLabel5NotSignBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+12) := by
  simp [nativeLabel5NotSignBranchInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,
    setIp,ip,sign,BitVec.ofNat_add_ofNat]

theorem nativeLabel5_notSignSkip_ip {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
      machine).ip = BitVec.ofNat 16 (target+18) := by
  simp [nativeDispatchRootEqualSkipInstruction,RuntimeCore.execute,setIp,ip,
    BitVec.ofNat_add_ofNat]

theorem nativeLabel5_runtimeJump_ip {machine : State} {target : Nat}
    (bound : target+21 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+18)) :
    (RuntimeCore.execute false (nativeLabel5RuntimeJumpInstruction target) 3
      machine).ip = BitVec.ofNat 16 415 := by
  exact resolvedRuntimePatch_execute_ip machine (target+18) 415
    (by omega) ip

theorem nativeLabel5_notSignBranch_memory (machine : State) :
    (RuntimeCore.execute false nativeLabel5NotSignBranchInstruction 2
      machine).memory = machine.memory := by
  cases sign : machine.flags.sign <;>
    simp [nativeLabel5NotSignBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,sign]

theorem nativeLabel5_notSignBranch_segments (machine : State) :
    (RuntimeCore.execute false nativeLabel5NotSignBranchInstruction 2
      machine).segments = machine.segments := by
  cases sign : machine.flags.sign <;>
    simp [nativeLabel5NotSignBranchInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      conditionHolds,setIp,sign]

/-- The two relocated exits which are taken directly by the label-5 flag
    tests.  They are distinct from the fallthrough skips and from the final
    raw-415 jump. -/
def nativeLabel5EqualJumpInstruction (target equalTarget : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (equalTarget+65536-(target+10)))

def nativeLabel5NotSignJumpInstruction (target notSignTarget : Nat) :
    RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 (notSignTarget+65536-(target+18)))

theorem nativeLabel5_equalJump_decode (target equalTarget : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes equalTarget (target+10)) ++ suffix) =
        some (.base (nativeLabel5EqualJumpInstruction target equalTarget),3) := by
  simpa [nativeLabel5EqualJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+7) equalTarget suffix

theorem nativeLabel5_notSignJump_decode (target notSignTarget : Nat)
    (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes notSignTarget (target+18)) ++ suffix) =
        some (.base (nativeLabel5NotSignJumpInstruction target notSignTarget),3) := by
  simpa [nativeLabel5NotSignJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode (target+15) notSignTarget suffix

theorem fetch_nativeLabel5_equalJump {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes equalTarget (target+10) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+7) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(7+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b7 := loaded.equal 7 (BitVec.ofNat 8 0xe9) (by
    simp [nativeLabel5EqualRouteBytes,relativeBytes,wordBytes])
  have b8 := loaded.equal 8
    (BitVec.ofNat 8 ((equalTarget+65536-(target+10))%256)) (by
      simp [nativeLabel5EqualRouteBytes,relativeBytes,wordBytes])
  have b9 := loaded.equal 9
    (BitVec.ofNat 8 (((equalTarget+65536-(target+10))%65536)/256%256)) (by
      simp [nativeLabel5EqualRouteBytes,relativeBytes,wordBytes])
  rw [b7,b8,b9]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem fetch_nativeLabel5_notSignJump {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    (fetch machine).take 3 =
      [0xe9] ++ relativeBytes notSignTarget (target+18) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+15) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(15+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b5 := loaded.notSign 5 (BitVec.ofNat 8 0xe9) (by
    simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes])
  have b6 := loaded.notSign 6
    (BitVec.ofNat 8 ((notSignTarget+65536-(target+18))%256)) (by
      simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes])
  have b7 := loaded.notSign 7
    (BitVec.ofNat 8 (((notSignTarget+65536-(target+18))%65536)/256%256)) (by
      simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes])
  rw [b5,b6,b7]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeLabel5_equalJump_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeLabel5EqualJumpInstruction target equalTarget) 3 machine) := by
  have fetched := fetch_nativeLabel5_equalJump loaded cs ip
  have decoded := nativeLabel5_equalJump_decode target equalTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeLabel5EqualJumpInstruction target equalTarget),3,
    decoded,.base false
      (nativeLabel5EqualJumpInstruction target equalTarget) 3 machine⟩

theorem nativeLabel5_notSignJump_step {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (nativeLabel5NotSignJumpInstruction target notSignTarget) 3 machine) := by
  have fetched := fetch_nativeLabel5_notSignJump loaded cs ip
  have decoded := nativeLabel5_notSignJump_decode target notSignTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeLabel5NotSignJumpInstruction target notSignTarget),3,
    decoded,.base false
      (nativeLabel5NotSignJumpInstruction target notSignTarget) 3 machine⟩

theorem nativeLabel5_equalBranch_ip_of_zero {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+2))
    (zero : machine.flags.zero = true) :
    (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+7) := by
  rw [nativeDispatchRoot_equalBranch_ip,zero]
  simp [ip,signedByte,BitVec.ofNat_add_ofNat]

theorem nativeLabel5_notSignBranch_ip_of_not_sign {machine : State}
    {target : Nat} (ip : machine.ip = BitVec.ofNat 16 (target+10))
    (sign : machine.flags.sign = false) :
    (RuntimeCore.execute false nativeLabel5NotSignBranchInstruction 2
      machine).ip = BitVec.ofNat 16 (target+15) := by
  simp [nativeLabel5NotSignBranchInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,
    setIp,ip,sign,signedByte,BitVec.ofNat_add_ofNat]

theorem nativeLabel5_equalJump_ip {machine : State}
    {target equalTarget : Nat} (bound : target+10 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    (RuntimeCore.execute false
      (nativeLabel5EqualJumpInstruction target equalTarget) 3 machine).ip =
        BitVec.ofNat 16 equalTarget := by
  exact resolvedRuntimePatch_execute_ip machine (target+7) equalTarget
    (by omega) ip

theorem nativeLabel5_notSignJump_ip {machine : State}
    {target notSignTarget : Nat} (bound : target+18 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    (RuntimeCore.execute false
      (nativeLabel5NotSignJumpInstruction target notSignTarget) 3 machine).ip =
        BitVec.ofNat 16 notSignTarget := by
  exact resolvedRuntimePatch_execute_ip machine (target+15) notSignTarget
    (by omega) ip

theorem nativeLabel5_route_steps {image : Image} {afterTest : State}
    {target equalTarget notSignTarget : Nat}
    (bound : target+21 ≤ 65536)
    (loaded : NativeLabel5RouteLoaded image afterTest target equalTarget
      notSignTarget)
    (cs : afterTest.segments .cs =
      BitVec.ofNat 16 image.executionSegment)
    (ip : afterTest.ip = BitVec.ofNat 16 (target+2))
    (zero : afterTest.flags.zero = false)
    (sign : afterTest.flags.sign = true) :
    ∃ afterEqual afterEqualSkip afterNotSign afterNotSignSkip afterJump,
      ArchitectureCore.Step afterTest afterEqual ∧
      ArchitectureCore.Step afterEqual afterEqualSkip ∧
      ArchitectureCore.Step afterEqualSkip afterNotSign ∧
      ArchitectureCore.Step afterNotSign afterNotSignSkip ∧
      ArchitectureCore.Step afterNotSignSkip afterJump ∧
      ArchitectureCore.Steps 5 afterTest afterJump ∧
      afterJump.ip = BitVec.ofNat 16 415 := by
  let afterEqual := RuntimeCore.execute false
    nativeDispatchRootEqualBranchInstruction 2 afterTest
  have equalStep : ArchitectureCore.Step afterTest afterEqual :=
    nativeLabel5_equalBranch_step loaded cs ip
  have equalIp : afterEqual.ip = BitVec.ofNat 16 (target+4) :=
    nativeLabel5_equalBranch_ip_of_not_zero ip zero
  have equalMemory : afterEqual.memory = afterTest.memory :=
    nativeDispatchRoot_equalBranch_memory afterTest
  have equalSegments : afterEqual.segments = afterTest.segments :=
    nativeDispatchRoot_equalBranch_segments afterTest
  have equalLoaded := loaded.memory_frame equalMemory
  have equalCs : afterEqual.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [equalSegments]
    exact cs
  let afterEqualSkip := RuntimeCore.execute false
    nativeDispatchRootEqualSkipInstruction 3 afterEqual
  have equalSkipStep : ArchitectureCore.Step afterEqual afterEqualSkip :=
    nativeLabel5_equalSkip_step equalLoaded equalCs equalIp
  have equalSkipIp : afterEqualSkip.ip = BitVec.ofNat 16 (target+10) :=
    nativeLabel5_equalSkip_ip equalIp
  have equalSkipLoaded := equalLoaded.memory_frame
    (nativeDispatchRoot_equalSkip_memory afterEqual)
  have equalSkipCs : afterEqualSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterEqual.segments .cs = _
    exact equalCs
  let afterNotSign := RuntimeCore.execute false
    nativeLabel5NotSignBranchInstruction 2 afterEqualSkip
  have notSignStep : ArchitectureCore.Step afterEqualSkip afterNotSign :=
    nativeLabel5_notSignBranch_step equalSkipLoaded equalSkipCs equalSkipIp
  have equalFlags : afterEqual.flags = afterTest.flags :=
    nativeDispatchRoot_equalBranch_flags afterTest
  have skipFlags : afterEqualSkip.flags = afterEqual.flags := by rfl
  have skipSign : afterEqualSkip.flags.sign = true := by
    rw [skipFlags,equalFlags]
    exact sign
  have notSignIp : afterNotSign.ip = BitVec.ofNat 16 (target+12) :=
    nativeLabel5_notSignBranch_ip_of_sign equalSkipIp skipSign
  have notSignLoaded := equalSkipLoaded.memory_frame
    (nativeLabel5_notSignBranch_memory afterEqualSkip)
  have notSignCs : afterNotSign.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeLabel5_notSignBranch_segments]
    exact equalSkipCs
  let afterNotSignSkip := RuntimeCore.execute false
    nativeDispatchRootEqualSkipInstruction 3 afterNotSign
  have notSignSkipStep : ArchitectureCore.Step afterNotSign afterNotSignSkip :=
    nativeLabel5_notSignSkip_step notSignLoaded notSignCs notSignIp
  have notSignSkipIp : afterNotSignSkip.ip = BitVec.ofNat 16 (target+18) :=
    nativeLabel5_notSignSkip_ip notSignIp
  have notSignSkipLoaded := notSignLoaded.memory_frame
    (nativeDispatchRoot_equalSkip_memory afterNotSign)
  have notSignSkipCs : afterNotSignSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterNotSign.segments .cs = _
    exact notSignCs
  let afterJump := RuntimeCore.execute false
    (nativeLabel5RuntimeJumpInstruction target) 3 afterNotSignSkip
  have jumpStep : ArchitectureCore.Step afterNotSignSkip afterJump :=
    nativeLabel5_runtimeJump_step notSignSkipLoaded notSignSkipCs notSignSkipIp
  have jumpIp : afterJump.ip = BitVec.ofNat 16 415 :=
    nativeLabel5_runtimeJump_ip bound notSignSkipIp
  exact ⟨afterEqual,afterEqualSkip,afterNotSign,afterNotSignSkip,afterJump,
    equalStep,equalSkipStep,notSignStep,notSignSkipStep,jumpStep,
    .succ equalStep (.succ equalSkipStep (.succ notSignStep
      (.succ notSignSkipStep (.succ jumpStep (.zero _))))),jumpIp⟩

/-- Every possible flag outcome of the actual label-5 `TEST AX,AX` has a
    decoded route.  Equality lands at raw468, a nonnegative nonzero word lands
    at raw374, and a negative nonzero word follows the existing five-step
    fallthrough route to raw415. -/
theorem nativeLabel5_allFlagRoutes {image : Image} {afterTest : State}
    {target equalTarget notSignTarget : Nat}
    (bound : target+21 ≤ 65536)
    (loaded : NativeLabel5RouteLoaded image afterTest target equalTarget
      notSignTarget)
    (cs : afterTest.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : afterTest.ip = BitVec.ofNat 16 (target+2)) :
    (∃ afterEqual afterJump : State,
      afterTest.flags.zero = true ∧
      ArchitectureCore.Steps 2 afterTest afterJump ∧
      afterJump.ip = BitVec.ofNat 16 equalTarget) ∨
    (∃ afterEqual afterSkip afterNotSign afterJump : State,
      afterTest.flags.zero = false ∧ afterTest.flags.sign = false ∧
      ArchitectureCore.Steps 4 afterTest afterJump ∧
      afterJump.ip = BitVec.ofNat 16 notSignTarget) ∨
    (∃ afterJump,
      afterTest.flags.zero = false ∧ afterTest.flags.sign = true ∧
      ArchitectureCore.Steps 5 afterTest afterJump ∧
      afterJump.ip = BitVec.ofNat 16 415) := by
  cases zero : afterTest.flags.zero with
  | false =>
      cases sign : afterTest.flags.sign with
      | false =>
          let afterEqual := RuntimeCore.execute false
            nativeDispatchRootEqualBranchInstruction 2 afterTest
          have equalStep := nativeLabel5_equalBranch_step loaded cs ip
          have equalIp := nativeLabel5_equalBranch_ip_of_not_zero ip zero
          have equalLoaded := loaded.memory_frame
            (nativeDispatchRoot_equalBranch_memory afterTest)
          have equalCs : afterEqual.segments .cs =
              BitVec.ofNat 16 image.executionSegment := by
            rw [nativeDispatchRoot_equalBranch_segments]
            exact cs
          let afterSkip := RuntimeCore.execute false
            nativeDispatchRootEqualSkipInstruction 3 afterEqual
          have skipStep := nativeLabel5_equalSkip_step equalLoaded equalCs equalIp
          have skipIp := nativeLabel5_equalSkip_ip equalIp
          have skipLoaded := equalLoaded.memory_frame
            (nativeDispatchRoot_equalSkip_memory afterEqual)
          have skipCs : afterSkip.segments .cs =
              BitVec.ofNat 16 image.executionSegment := by
            change afterEqual.segments .cs = _
            exact equalCs
          let afterNotSign := RuntimeCore.execute false
            nativeLabel5NotSignBranchInstruction 2 afterSkip
          have notSignStep := nativeLabel5_notSignBranch_step skipLoaded skipCs skipIp
          have equalFlags : afterEqual.flags = afterTest.flags :=
            nativeDispatchRoot_equalBranch_flags afterTest
          have skipFlags : afterSkip.flags = afterEqual.flags := by rfl
          have skipSign : afterSkip.flags.sign = false := by
            rw [skipFlags,equalFlags]
            exact sign
          have notSignIp := nativeLabel5_notSignBranch_ip_of_not_sign skipIp skipSign
          have notSignLoaded := skipLoaded.memory_frame
            (nativeLabel5_notSignBranch_memory afterSkip)
          have notSignCs : afterNotSign.segments .cs =
              BitVec.ofNat 16 image.executionSegment := by
            rw [nativeLabel5_notSignBranch_segments]
            exact skipCs
          let afterJump := RuntimeCore.execute false
            (nativeLabel5NotSignJumpInstruction target notSignTarget) 3
            afterNotSign
          have jumpStep := nativeLabel5_notSignJump_step notSignLoaded
            notSignCs notSignIp
          have jumpIp := nativeLabel5_notSignJump_ip
            (notSignTarget := notSignTarget) (by omega) notSignIp
          exact Or.inr (Or.inl ⟨afterEqual,afterSkip,afterNotSign,afterJump,
            rfl,rfl,.succ equalStep (.succ skipStep (.succ notSignStep
              (.succ jumpStep (.zero _)))),jumpIp⟩)
      | true =>
          obtain ⟨afterEqual,afterSkip,afterNotSign,afterNotSignSkip,afterJump,
              _equalStep,_skipStep,_notSignStep,_notSignSkipStep,_jumpStep,
              steps,jumpIp⟩ :=
            nativeLabel5_route_steps bound loaded cs ip zero sign
          exact Or.inr (Or.inr ⟨afterJump,rfl,rfl,steps,jumpIp⟩)
  | true =>
      let afterEqual := RuntimeCore.execute false
        nativeDispatchRootEqualBranchInstruction 2 afterTest
      have equalStep := nativeLabel5_equalBranch_step loaded cs ip
      have equalIp := nativeLabel5_equalBranch_ip_of_zero ip zero
      have equalLoaded := loaded.memory_frame
        (nativeDispatchRoot_equalBranch_memory afterTest)
      have equalCs : afterEqual.segments .cs =
          BitVec.ofNat 16 image.executionSegment := by
        rw [nativeDispatchRoot_equalBranch_segments]
        exact cs
      let afterJump := RuntimeCore.execute false
        (nativeLabel5EqualJumpInstruction target equalTarget) 3 afterEqual
      have jumpStep := nativeLabel5_equalJump_step equalLoaded equalCs equalIp
      have jumpIp := nativeLabel5_equalJump_ip (equalTarget := equalTarget)
        (by omega) equalIp
      exact Or.inl ⟨afterEqual,afterJump,rfl,
        .succ equalStep (.succ jumpStep (.zero _)),jumpIp⟩

/-- The complete mismatch tail executes the actual restore and relocated
jump, then takes the first real instruction at the common label-5 evaluator
continuation. -/
theorem NativeSourceCellRejectBranchPost.taken_jump_rejectTail_label5_steps
    {text : String} {image : Image} {before afterCmp afterBranch : State}
    {target reject node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (rejectFound : lookupLabel image.labels (10000+node) = .ok reject)
    (post : NativeSourceCellRejectBranchPost image before afterCmp afterBranch
      target reject)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (zero : afterCmp.flags.zero = false) :
    ∃ label5 afterJump afterMov afterPop afterTailJump afterTest,
      lookupLabel image.labels 5 = .ok label5 ∧
      ArchitectureCore.Step afterBranch afterJump ∧
      ArchitectureCore.Step afterJump afterMov ∧
      ArchitectureCore.Step afterMov afterPop ∧
      ArchitectureCore.Step afterPop afterTailJump ∧
      ArchitectureCore.Step afterTailJump afterTest ∧
      CodeBytesLoaded image afterTest ∧
      afterTest.segments .cs = BitVec.ofNat 16 image.executionSegment ∧
      afterPop.regs .si = before.regs .si ∧
      afterPop.regs .sp = afterMov.regs .sp+2 ∧
      afterTailJump.ip = BitVec.ofNat 16 label5 ∧
      afterTest.ip = BitVec.ofNat 16 (label5+2) ∧
      afterTailJump.regs .ax = BitVec.ofNat 16 (32768+4*node) ∧
      afterTest.flags.zero = false ∧
      afterTest.flags.sign = true ∧
      afterTest.flags = wordLogicFlags
        (afterTailJump.regs .ax &&& afterTailJump.regs .ax)
        afterTailJump.flags false := by
  obtain ⟨afterJump,afterMov,jumpStep,movStep,jumpIp,movIp,movAx,movSi,
      movSp,movSaved,movSegments,movCode⟩ :=
    post.taken_jump_rejectTarget_step compiled nodeBound rejectFound cs zero
  obtain ⟨codeReject,label5,codeFound,label5Found,baseBound,tailCode⟩ :=
    fullCompile_nativeSourceCellRejectTailCode compiled node nodeBound
  have rejectEq : codeReject = reject := by
    rw [rejectFound] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeReject
  have tailLoaded := nativeSourceCellRejectTailLoaded_of_code baseBound
    (by simpa [nativeSourceCellRejectTailBytes] using tailCode) movCode
  have movCs : afterMov.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [movSegments]
    exact cs
  let afterPop := RuntimeCore.execute false
    nativeSourceCellRejectPopInstruction 1 afterMov
  have popStep : ArchitectureCore.Step afterMov afterPop :=
    nativeSourceCell_rejectPop_step tailLoaded movCs movIp
  have popIp : afterPop.ip = BitVec.ofNat 16 (reject+4) := by
    change afterMov.ip + BitVec.ofNat 16 1 = BitVec.ofNat 16 (reject+4)
    rw [movIp]
    simpa using BitVec.ofNat_add_ofNat (reject+3) 1
  have popSi : afterPop.regs .si = before.regs .si := by
    change loadWord afterMov .ss (afterMov.regs .sp) = before.regs .si
    exact movSaved
  have popSp : afterPop.regs .sp = afterMov.regs .sp+2 := by
    rfl
  have popCode : CodeBytesLoaded image afterPop := by
    intro i byte selected
    change afterMov.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact movCode i byte selected
  have popTailLoaded : NativeSourceCellRejectTailLoaded image afterPop reject
      node label5 := by
    intro i byte selected
    change afterMov.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (reject+i))) = byte
    exact tailLoaded i byte selected
  have popCs : afterPop.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterMov.segments .cs = _
    exact movCs
  let afterTailJump := RuntimeCore.execute false
    (nativeSourceCellRejectTailJumpInstruction reject label5) 3 afterPop
  have tailJumpStep : ArchitectureCore.Step afterPop afterTailJump :=
    nativeSourceCell_rejectTailJump_step popTailLoaded popCs popIp
  have codeTakeLength :
      ((image.code.drop (reject-image.layout.codeStart)).take 7).length = 7 := by
    rw [tailCode]
    simp [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes]
  rw [List.length_take] at codeTakeLength
  have dropLong : 7 ≤
      (image.code.drop (reject-image.layout.codeStart)).length := by omega
  rw [List.length_drop] at dropLong
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have rejectBound : reject+7 ≤ 65536 := by omega
  have tailJumpIp : afterTailJump.ip = BitVec.ofNat 16 label5 :=
    nativeSourceCell_rejectTailJump_ip rejectBound popIp
  have tailJumpCode : CodeBytesLoaded image afterTailJump := by
    intro i byte selected
    change afterPop.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact popCode i byte selected
  have tailJumpCs : afterTailJump.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterPop.segments .cs = _
    exact popCs
  obtain ⟨testTarget,testFound,testBound,testCode⟩ :=
    fullCompile_nativeLabel5TestCode compiled
  have targetEq : testTarget = label5 := by
    rw [label5Found] at testFound
    exact (Except.ok.inj testFound).symm
  subst testTarget
  have testLoaded := nativeLabel5TestLoaded_of_code testBound (by
    simpa [nativeLabel5TestBytes] using testCode) tailJumpCode
  let afterTest := RuntimeCore.execute false nativeLabel5TestInstruction 2
    afterTailJump
  have testStep : ArchitectureCore.Step afterTailJump afterTest :=
    nativeLabel5_test_step testLoaded tailJumpCs tailJumpIp
  have testCodeLoaded : CodeBytesLoaded image afterTest := by
    intro i byte selected
    change afterTailJump.memory
      (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact tailJumpCode i byte selected
  have testCs : afterTest.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterTailJump.segments .cs = _
    exact tailJumpCs
  have testIp : afterTest.ip = BitVec.ofNat 16 (label5+2) := by
    change afterTailJump.ip + BitVec.ofNat 16 2 = BitVec.ofNat 16 (label5+2)
    rw [tailJumpIp]
    simpa using BitVec.ofNat_add_ofNat label5 2
  have testFlags : afterTest.flags = wordLogicFlags
      (afterTailJump.regs .ax &&& afterTailJump.regs .ax)
      afterTailJump.flags false := by
    rfl
  have tailJumpAx : afterTailJump.regs .ax =
      BitVec.ofNat 16 (32768+4*node) := by
    change afterPop.regs .ax = _
    change afterMov.regs .ax = _
    exact movAx
  have capacity := fullCompile_heapCapacity compiled
  rw [fullCompile_heap_layout compiled] at capacity
  have pointerBound : 32768+4*node < 65536 := by
    simp [pointerWord] at capacity
    omega
  have pointerHigh : 32768 ≤ 32768+4*node := by omega
  have pointerNe : BitVec.ofNat 16 (32768+4*node) ≠ 0 := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt pointerBound] at numeric
  have testZero : afterTest.flags.zero = false := by
    rw [testFlags,tailJumpAx]
    simp [wordLogicFlags,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt pointerBound,pointerNe]
    exact pointerNe
  have testSign : afterTest.flags.sign = true := by
    rw [testFlags,tailJumpAx]
    simp [wordLogicFlags,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt pointerBound,pointerHigh]
  exact ⟨label5,afterJump,afterMov,afterPop,afterTailJump,afterTest,
    label5Found,jumpStep,movStep,popStep,tailJumpStep,testStep,testCodeLoaded,
    testCs,popSi,popSp,tailJumpIp,testIp,tailJumpAx,testZero,testSign,
    testFlags⟩

/-- A complete source-cell header mismatch executes the five-instruction
prefix and the five-instruction reject tail, restores `SI`, and performs the
first actual `TEST AX,AX` at label 5.  The implication exposes the decoded
comparison outcome without replacing it by a source-level assumption. -/
theorem fullCompile_sourceCellContinuation_mismatch_label5_steps
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target reject head tail afterCmp afterBranch,
      image.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel image.labels (1000+node) = .ok target ∧
      lookupLabel image.labels (10000+node) = .ok reject ∧
      ArchitectureCore.Steps 5 machine afterBranch ∧
      NativeSourceCellRejectBranchPost image machine afterCmp afterBranch
        target reject ∧
      (afterCmp.flags.zero = false →
        ∃ (label5 : Nat) (afterJump afterMov afterPop afterTailJump afterTest : State),
          lookupLabel image.labels 5 = .ok label5 ∧
          ArchitectureCore.Steps 10 machine afterTest ∧
          CodeBytesLoaded image afterTest ∧
          afterTest.segments .cs =
            BitVec.ofNat 16 image.executionSegment ∧
          afterPop.regs .si = machine.regs .si ∧
          afterPop.regs .sp = afterMov.regs .sp+2 ∧
          afterTailJump.ip = BitVec.ofNat 16 label5 ∧
          afterTest.ip = BitVec.ofNat 16 (label5+2) ∧
          afterTailJump.regs .ax = BitVec.ofNat 16 (32768+4*node) ∧
          afterTest.flags.zero = false ∧
          afterTest.flags.sign = true ∧
          afterTest.flags = wordLogicFlags
            (afterTailJump.regs .ax &&& afterTailJump.regs .ax)
            afterTailJump.flags false) := by
  obtain ⟨target,reject,head,tail,afterCmp,afterBranch,cell,found,rejectFound,
      prefixSteps,post⟩ :=
    fullCompile_sourceCellContinuation_rejectBranch_steps compiled nodeBound
      codeLoaded cs ss stackUpper continuation
  refine ⟨target,reject,head,tail,afterCmp,afterBranch,cell,found,rejectFound,
    prefixSteps,post,?_⟩
  intro zero
  obtain ⟨label5,afterJump,afterMov,afterPop,afterTailJump,afterTest,
      label5Found,jumpStep,movStep,popStep,tailJumpStep,testStep,testCodeLoaded,
      testCs,popSi,popSp,tailJumpIp,testIp,tailJumpAx,testZero,testSign,
      testFlags⟩ :=
    post.taken_jump_rejectTail_label5_steps compiled nodeBound rejectFound cs zero
  have tailSteps : ArchitectureCore.Steps 5 afterBranch afterTest :=
    .succ jumpStep (.succ movStep (.succ popStep (.succ tailJumpStep
      (.succ testStep (.zero _)))))
  have completeSteps : ArchitectureCore.Steps 10 machine afterTest := by
    simpa using architectureSteps_append prefixSteps tailSteps
  exact ⟨label5,afterJump,afterMov,afterPop,afterTailJump,afterTest,
    label5Found,completeSteps,testCodeLoaded,testCs,popSi,popSp,tailJumpIp,
    testIp,tailJumpAx,testZero,testSign,testFlags⟩

/-- The actual mismatch route consumes the label-5 TEST flags: `JZ` falls
through and executes its near skip, `JNS` likewise falls through and skips its
relocated target, and the final compiler jump lands at runtime offset 415. -/
theorem fullCompile_sourceCellContinuation_mismatch_runtime415_steps
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ss : machine.segments .ss = BitVec.ofNat 16 0x7c0)
    (stackUpper : (machine.regs .sp-2).toNat+1 < 32768)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target reject head tail afterCmp afterBranch,
      image.initialHeap.toList[node]? = some (head,tail) ∧
      lookupLabel image.labels (1000+node) = .ok target ∧
      lookupLabel image.labels (10000+node) = .ok reject ∧
      ArchitectureCore.Steps 5 machine afterBranch ∧
      NativeSourceCellRejectBranchPost image machine afterCmp afterBranch
        target reject ∧
      (afterCmp.flags.zero = false →
        ∃ afterTest afterRuntime,
          ArchitectureCore.Steps 10 machine afterTest ∧
          ArchitectureCore.Steps 5 afterTest afterRuntime ∧
          ArchitectureCore.Steps 15 machine afterRuntime ∧
          afterRuntime.ip = BitVec.ofNat 16 415) := by
  obtain ⟨target,reject,head,tail,afterCmp,afterBranch,cell,targetFound,
      rejectFound,prefixSteps,post,mismatch⟩ :=
    fullCompile_sourceCellContinuation_mismatch_label5_steps compiled nodeBound
      codeLoaded cs ss stackUpper continuation
  refine ⟨target,reject,head,tail,afterCmp,afterBranch,cell,targetFound,
    rejectFound,prefixSteps,post,?_⟩
  intro zero
  obtain ⟨label5,afterJump,afterMov,afterPop,afterTailJump,afterTest,
      label5Found,tenSteps,testCode,testCs,_popSi,_popSp,_tailJumpIp,testIp,
      _tailJumpAx,testZero,testSign,_testFlags⟩ := mismatch zero
  obtain ⟨routeTarget,equalTarget,notSignTarget,routeFound,_equalFound,
      _notSignFound,_raw415Found,baseBound,equalCode,notSignCode⟩ :=
    fullCompile_nativeLabel5RouteCode compiled
  have routeEq : routeTarget = label5 := by
    rw [label5Found] at routeFound
    exact (Except.ok.inj routeFound).symm
  subst routeTarget
  have routeLoaded := nativeLabel5RouteLoaded_of_code baseBound
    (by simpa [nativeLabel5EqualRouteBytes] using equalCode)
    (by simpa [nativeLabel5NotSignRouteBytes] using notSignCode) testCode
  have codeLength :
      ((image.code.drop ((label5-image.layout.codeStart)+10)).take 11).length =
        11 := by
    rw [notSignCode]
    simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes]
  rw [List.length_take] at codeLength
  have dropLong : 11 ≤
      (image.code.drop ((label5-image.layout.codeStart)+10)).length := by omega
  rw [List.length_drop] at dropLong
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have routeBound : label5+21 ≤ 65536 := by omega
  obtain ⟨afterEqual,afterEqualSkip,afterNotSign,afterNotSignSkip,afterRuntime,
      _equalStep,_equalSkipStep,_notSignStep,_notSignSkipStep,_jumpStep,
      routeSteps,runtimeIp⟩ :=
    nativeLabel5_route_steps routeBound routeLoaded testCs testIp testZero
      testSign
  have fifteenSteps : ArchitectureCore.Steps 15 machine afterRuntime := by
    simpa using architectureSteps_append tenSteps routeSteps
  exact ⟨afterTest,afterRuntime,tenSteps,routeSteps,fifteenSteps,runtimeIp⟩

/-- The source-cell comparison is total at its first split.  A matching cell
    falls through into its selected body; a mismatch executes the real reject
    tail and the negative label-5 route to raw415. -/
theorem NativeSourceCellRejectBranchPost.allCompareRoutes
    {text : String} {image : Image} {before afterCmp afterBranch : State}
    {target reject node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (rejectFound : lookupLabel image.labels (10000+node) = .ok reject)
    (post : NativeSourceCellRejectBranchPost image before afterCmp afterBranch
      target reject)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    (afterCmp.flags.zero = true →
      afterBranch.ip = BitVec.ofNat 16 (target+12)) ∧
    (afterCmp.flags.zero = false →
      ∃ afterTest afterRuntime,
        ArchitectureCore.Steps 5 afterBranch afterTest ∧
        ArchitectureCore.Steps 5 afterTest afterRuntime ∧
        ArchitectureCore.Steps 10 afterBranch afterRuntime ∧
        afterRuntime.ip = BitVec.ofNat 16 415) := by
  constructor
  · exact post.fallthrough
  · intro zero
    obtain ⟨label5,afterJump,afterMov,afterPop,afterTailJump,afterTest,
        label5Found,jumpStep,movStep,popStep,tailJumpStep,testStep,testCode,
        testCs,_popSi,_popSp,_tailJumpIp,testIp,_tailJumpAx,testZero,testSign,
        _testFlags⟩ :=
      post.taken_jump_rejectTail_label5_steps compiled nodeBound rejectFound cs zero
    have rejectSteps : ArchitectureCore.Steps 5 afterBranch afterTest :=
      .succ jumpStep (.succ movStep (.succ popStep (.succ tailJumpStep
        (.succ testStep (.zero _)))))
    obtain ⟨routeTarget,equalTarget,notSignTarget,routeFound,_equalFound,
        _notSignFound,_raw415Found,baseBound,equalCode,notSignCode⟩ :=
      fullCompile_nativeLabel5RouteCode compiled
    have routeEq : routeTarget = label5 := by
      rw [label5Found] at routeFound
      exact (Except.ok.inj routeFound).symm
    subst routeTarget
    have routeLoaded := nativeLabel5RouteLoaded_of_code baseBound
      (by simpa [nativeLabel5EqualRouteBytes] using equalCode)
      (by simpa [nativeLabel5NotSignRouteBytes] using notSignCode) testCode
    have codeLength :
        ((image.code.drop ((label5-image.layout.codeStart)+10)).take 11).length =
          11 := by
      rw [notSignCode]
      simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes]
    rw [List.length_take] at codeLength
    have dropLong : 11 ≤
        (image.code.drop ((label5-image.layout.codeStart)+10)).length := by omega
    rw [List.length_drop] at dropLong
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    have routeBound : label5+21 ≤ 65536 := by omega
    obtain ⟨afterEqual,afterEqualSkip,afterNotSign,afterNotSignSkip,afterRuntime,
        _equalStep,_equalSkipStep,_notSignStep,_notSignSkipStep,_jumpStep,
        routeSteps,runtimeIp⟩ :=
      nativeLabel5_route_steps routeBound routeLoaded testCs testIp testZero
        testSign
    have complete : ArchitectureCore.Steps 10 afterBranch afterRuntime := by
      simpa using architectureSteps_append rejectSteps routeSteps
    exact ⟨afterTest,afterRuntime,rejectSteps,routeSteps,complete,runtimeIp⟩

/-- A source-cell enclosing continuation produced by arbitrary-depth dispatch
takes the first real evaluator-body step at its actual compiler label. -/
theorem fullCompile_sourceCellContinuation_push_step
    {text : String} {image : Image} {machine : State} {node : Nat}
    (compiled : Full.compile text = .ok image)
    (nodeBound : node < image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (continuation : ∃ target sourceCell,
      lookupLabel image.labels (1000+node) = .ok target ∧
      imageHeap image node = some sourceCell ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target,
      lookupLabel image.labels (1000+node) = .ok target ∧
      ArchitectureCore.Step machine
        (RuntimeCore.execute false nativeSourceCellPushInstruction 1 machine) := by
  obtain ⟨target,sourceCell,found,sourceLookup,ip⟩ := continuation
  obtain ⟨codeTarget,codeFound,bound,code⟩ :=
    fullCompile_nativeSourceCellPushCode compiled node nodeBound
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have pushLoaded := nativeSourceCellPushLoaded_of_code bound code codeLoaded
  exact ⟨target,found,nativeSourceCell_push_step pushLoaded cs ip⟩

/-- The common label-5 continuation already has enough compiler provenance to
execute its first real evaluator instruction, `TEST AX, AX`. -/
theorem fullCompile_label5Continuation_test_step {text : String} {image : Image}
    {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fallback : ∃ target, lookupLabel image.labels 5 = .ok target ∧
      machine.ip = BitVec.ofNat 16 target) :
    ∃ target,
      lookupLabel image.labels 5 = .ok target ∧
      ArchitectureCore.Step machine
        (RuntimeCore.execute false nativeLabel5TestInstruction 2 machine) := by
  obtain ⟨target,found,ip⟩ := fallback
  obtain ⟨codeTarget,codeFound,bound,code⟩ :=
    fullCompile_nativeLabel5TestCode compiled
  have targetEq : codeTarget = target := by
    rw [found] at codeFound
    exact (Except.ok.inj codeFound).symm
  subst codeTarget
  have testLoaded := nativeLabel5TestLoaded_of_code bound (by
    simpa [nativeLabel5TestBytes] using code) loaded
  exact ⟨target,found,nativeLabel5_test_step testLoaded cs ip⟩

/-- Structural provenance for the complete balanced dispatch tree as it
    occurs in the actual assembly consumed by `Full.compileImage`.  The
    existential assembly lists are witnesses emitted by the compiler, not a
    reconstructed or finitely sampled byte pattern. -/
def NativeDispatchTreeAssemblyProvenance (image : Image) : Prop :=
  ∃ items subtreeCode outerBefore outerAfter external,
    Full.dispatchTree (image.initialHeap.size+1)
        (List.range image.initialHeap.size) = .ok subtreeCode ∧
    items = outerBefore ++ subtreeCode ++ outerAfter ∧
    assemble image.layout items external = .ok (image.code,image.labels)

/-- A successful native builder exposes the dispatch tree as one contiguous
    sublist of the exact assembly later passed to the assembler. -/
theorem buildNativeAssembly_dispatchTree_occurs {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ subtreeCode outerBefore outerAfter,
      Full.dispatchTree (source.initialHeap.size+1)
          (List.range source.initialHeap.size) = .ok subtreeCode ∧
      items = outerBefore ++ subtreeCode ++ outerAfter := by
  obtain ⟨subtreeCode,body,tree,shape⟩ :=
    buildNativeAssembly_dispatchTree_prefix built
  refine ⟨subtreeCode,
    Full.nativeEntryAssembly source ++ Full.stackGuard ++
      [Asm.jump (Full.dispatchLabel (List.range source.initialHeap.size))],
    body,tree,?_⟩
  rw [shape]
  simp [List.append_assoc]

/-- Package tree occurrence together with the exact successful assembler
    invocation before lifting it through `compileImage`. -/
theorem buildNativeAssembly_dispatchTree_satisfies
    (source : Image) (layout : Layout) (external : List (Nat × Nat)) :
    ResultSatisfies (Full.buildNativeAssembly source layout) (fun items =>
      ResultSatisfies (assemble layout items external) (fun output =>
        ∃ subtreeCode outerBefore outerAfter,
          Full.dispatchTree (source.initialHeap.size+1)
              (List.range source.initialHeap.size) = .ok subtreeCode ∧
          items = outerBefore ++ subtreeCode ++ outerAfter ∧
          assemble layout items external = .ok output)) := by
  rw [resultSatisfies_iff]
  intro items built
  rw [resultSatisfies_iff]
  intro output assembled
  obtain ⟨subtreeCode,outerBefore,outerAfter,tree,occurs⟩ :=
    buildNativeAssembly_dispatchTree_occurs built
  exact ⟨subtreeCode,outerBefore,outerAfter,tree,occurs,assembled⟩

set_option maxHeartbeats 1000000 in
theorem compileImage_dispatchTreeAssembly_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeDispatchTreeAssemblyProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeDispatchTreeAssemblyProvenance]
  intro _ _ _ _ _ _ _ _ _ _
  intro items built output assembled
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have certificate := buildNativeAssembly_dispatchTree_satisfies source
    {source.layout with codeLimit := 65536}
    ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
      (fun offset => (Full.rawLabel offset,offset)))
  have nested := resultSatisfies_of_eq_ok certificate built
  obtain ⟨subtreeCode,outerBefore,outerAfter,tree,occurs,assembled'⟩ :=
    resultSatisfies_of_eq_ok nested assembled
  exact ⟨items,subtreeCode,outerBefore,outerAfter,
    [468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
      (fun offset => (Full.rawLabel offset,offset)),tree,occurs,assembled'⟩

theorem fullCompile_dispatchTreeAssembly {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeDispatchTreeAssemblyProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
      rw [preparedResult] at compiled
      exact resultSatisfies_of_eq_ok
        (compileImage_dispatchTreeAssembly_satisfies source) compiled

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.nativeDispatchNodeAfterLeftJump_searchInvariant
#print axioms SlispCompiler.Correctness.nativeDispatchNodeAfterRightJump_searchInvariant
#print axioms SlispCompiler.Correctness.nativeDispatchNode_route_recursiveFrame
#print axioms SlispCompiler.Correctness.nativeDispatchNode_route_subtreeFrames
#print axioms SlispCompiler.Correctness.imageHeap_lookup_source
#print axioms SlispCompiler.Correctness.dispatchSemanticSearch_source_lookup
#print axioms SlispCompiler.Correctness.assemble_dispatchSubtree_head_node_code
#print axioms SlispCompiler.Correctness.fullCompile_dispatchSubtree_head_loaded
#print axioms SlispCompiler.Correctness.NativeDispatchMachineClosure.trans
#print axioms SlispCompiler.Correctness.fullCompile_dispatchSubtree_machine_layer
#print axioms SlispCompiler.Correctness.dispatchChildSelection_of_pairwise
#print axioms SlispCompiler.Correctness.dispatchChildSelection_range
#print axioms SlispCompiler.Correctness.dispatchChildSelection_initialHeap
#print axioms SlispCompiler.Correctness.fullCompile_dispatchSubtree_total_layer
#print axioms SlispCompiler.Correctness.fullCompile_dispatchSubtree_total
#print axioms SlispCompiler.Correctness.fullCompile_label5Continuation_test_step
#print axioms SlispCompiler.Correctness.fullCompile_dispatchTreeAssembly
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_reject_tail
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellRejectTailCode
#print axioms SlispCompiler.Correctness.nativeSourceCellRejectTailLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectPop_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectPop_step
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectTailJump_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectTailJump_step
#print axioms SlispCompiler.Correctness.NativeSourceCellRejectBranchPost.taken_jump_rejectTail_label5_steps
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_mismatch_label5_steps
#print axioms SlispCompiler.Correctness.nativeLabel5RouteLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeLabel5_equalBranch_step
#print axioms SlispCompiler.Correctness.nativeLabel5_equalSkip_step
#print axioms SlispCompiler.Correctness.nativeLabel5_notSignBranch_step
#print axioms SlispCompiler.Correctness.nativeLabel5_notSignSkip_step
#print axioms SlispCompiler.Correctness.nativeLabel5_runtimeJump_step
#print axioms SlispCompiler.Correctness.nativeLabel5_route_steps
#print axioms SlispCompiler.Correctness.nativeLabel5_allFlagRoutes
#print axioms SlispCompiler.Correctness.NativeSourceCellRejectBranchPost.allCompareRoutes
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_mismatch_runtime415_steps
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_push_byte
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellPushCode
#print axioms SlispCompiler.Correctness.nativeSourceCellPushLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_push_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_push_step
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_push_step
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_push_mov_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellPushMovCode
#print axioms SlispCompiler.Correctness.nativeSourceCellCode_stack_apart
#print axioms SlispCompiler.Correctness.CodeBytesLoaded.nativeSourceCell_stack_store
#print axioms SlispCompiler.Correctness.nativeSourceCellAfterPush_code
#print axioms SlispCompiler.Correctness.nativeSourceCellMovLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_mov_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_mov_step
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_push_mov_steps
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_load_window
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellLoadWindow
#print axioms SlispCompiler.Correctness.nativeSourceCellLoadLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_load_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_load_step
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_push_mov_load_steps
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_firstCmp_window
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellFirstCmpWindow
#print axioms SlispCompiler.Correctness.nativeSourceCellCmpLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_cmp_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_firstCmp_steps
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_reject_window
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellRejectWindow
#print axioms SlispCompiler.Correctness.nativeSourceCellRejectBranchLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectBranch_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectBranch_step
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectBranch_ip_of_not_zero
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectBranch_ip_of_zero
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectJump_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectJump_step
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectJump_ip
#print axioms SlispCompiler.Correctness.fullCompile_sourceCellContinuation_rejectBranch_steps
#print axioms SlispCompiler.Correctness.NativeSourceCellRejectBranchPost.taken_jump
#print axioms SlispCompiler.Correctness.assemble_nativeSourceCell_reject_target
#print axioms SlispCompiler.Correctness.fullCompile_nativeSourceCellRejectTargetCode
#print axioms SlispCompiler.Correctness.nativeSourceCellRejectTargetLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectTarget_decode
#print axioms SlispCompiler.Correctness.nativeSourceCell_rejectTarget_step
#print axioms SlispCompiler.Correctness.NativeSourceCellRejectBranchPost.taken_jump_rejectTarget_step
