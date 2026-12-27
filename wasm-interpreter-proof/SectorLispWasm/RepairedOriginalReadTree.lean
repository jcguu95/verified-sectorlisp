import SectorLispWasm.RepairedPrintAliasInput
import SectorLispWasm.RepairedOriginalReadCompose

namespace SectorLisp.WasmBridge.OriginalReadTree
open X86 AssemblyReader
open OriginalReadWords (key)
open OriginalReadCompose (advance)

/-- A serialized source object with its first byte already in pending and
    the remaining bytes followed by a real delimiter and arbitrary BIOS tail. -/
def Buffered (bytes : List Byte) (st : ReaderState) (delimiter : Byte)
    (suffix : List BiosKey) : Prop :=
  ∃ first body, bytes=first::body ∧ st.pending=first ∧
    st.eval.world.keys=body.map key++key delimiter::suffix

def NotClosing (st : ReaderState) : Prop :=
  ∀ result,scanToken st.pending [] st.eval.world.keys=some result →
    result.token≠[BitVec.ofNat 8 41]

theorem tree_first (depth leaves : Nat) :
    ∃ first body,PrintAliasInput.treeBytes depth leaves=first::body := by
  cases depth with
  | zero => exact ⟨65,[],rfl⟩
  | succ depth =>
    by_cases small : leaves≤1
    · exact ⟨65,[],by simp only [PrintAliasInput.treeBytes,ite_eq_left small]⟩
    · exact ⟨40,PrintAliasInput.treeBytes depth (leaves/2)++[32]++
        PrintAliasInput.treeBytes depth (leaves-leaves/2)++[41],by
          simp [PrintAliasInput.treeBytes,small,List.append_assoc]⟩

/-- The actual first byte of a serialized tree is A or an opening parenthesis. -/
theorem tree_first_kind {depth leaves : Nat} {first : Byte} {body : List Byte}
    (shape : PrintAliasInput.treeBytes depth leaves=first::body) :
    first=(65:Byte) ∨ first=(40:Byte) := by
  cases depth with
  | zero => simp only [PrintAliasInput.treeBytes,List.cons.injEq] at shape;exact Or.inl shape.1.symm
  | succ depth =>
    by_cases leaf : leaves≤1
    · simp only [PrintAliasInput.treeBytes,ite_eq_left leaf,List.cons.injEq] at shape
      exact Or.inl shape.1.symm
    · simp only [PrintAliasInput.treeBytes,ite_eq_right leaf,List.cons_append,
        List.append_assoc,List.cons.injEq] at shape
      exact Or.inr shape.1.symm

def Shape (leaves start : Nat) (pointer : Ptr) : Prop :=
  if leaves≤1 then ∃ symbol,pointer=.atom symbol
  else pointer=.cell (start+(2*leaves-3))

/-- Re-interning the same spelling selects its already established first
    match, preserving symbol, record order and frontier without a table premise. -/
theorem intern_again (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) :
    internName token (internName token records finish).records (internName token records finish).finish=
      internName token records finish := by
  rw [intern_name_existing (intern_name_first_match token records finish)]

private theorem scan_not_closing {st : ReaderState} {result : TokenScanResult}
    (scanned : scanToken st.pending [] st.eval.world.keys=some result)
    (different : result.token≠[BitVec.ofNat 8 41]) : NotClosing st := by
  intro other found
  have same : other=result := Option.some.inj (found.symm.trans scanned)
  simpa only [same] using different

private theorem read_leaf (context : ReaderContext) (st : ReaderState)
    (delimiter : Byte) (suffix : List BiosKey) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13)) (input : Buffered [65] st delimiter suffix) :
    ∃ out pointer events,ReadCost context st out pointer events 2 ∧
      out.pending=delimiter ∧ out.eval.world.keys=suffix ∧
      out.eval.data.next=st.eval.data.next ∧ NotClosing st ∧ (∃ symbol,pointer=.atom symbol) ∧
      out.records=(internName [65] st.records st.finish).records ∧
      out.finish=(internName [65] st.records st.finish).finish := by
  obtain ⟨first,body,shape,pending,keys⟩:=input
  have firstEq : first=(65:Byte) ∧ body=[] := by simpa only [List.cons.injEq] using shape.symm
  rcases firstEq with ⟨rfl,rfl⟩
  simp only [List.map_nil,List.nil_append] at keys
  let result : TokenScanResult := ⟨[BitVec.ofNat 8 65],delimiter,key delimiter,suffix,1⟩
  have scanned : scanToken st.pending [] st.eval.world.keys=some result := by
    rw [pending,keys]
    simpa [result] using OriginalReadWords.scan_buffered_word (65:Byte) [] [] delimiter suffix
      (by decide) (by simp) closing nonCr
  have read := ReadCost.token (context:=context) scanned
    (ReadObjectCost.atom (st:=scanState context st result)
      (by change [(65:Byte)]≠[BitVec.ofNat 8 40];decide)
      (by change [(65:Byte)]≠[];decide))
  refine ⟨internState (scanState context st result) [65],
    .atom (internName [65] st.records st.finish).symbol,scanEvents context st result,?_,rfl,rfl,rfl,?_,⟨_,rfl⟩,rfl,rfl⟩
  · simpa [result,scanState] using read
  · exact scan_not_closing scanned (by change [(65:Byte)]≠[BitVec.ofNat 8 41];decide)

/-- Every supported positive balanced A-tree has an ORIGINAL buffered READ,
    for any original state, non-CR delimiter at most41 and arbitrary BIOS tail.
    The proof composes source constructors, not a concrete parser computation.
    It retains exact source cost11*leaves-9, frontier growth2*leaves-2 and the
    actual delimiter/tail; original atomic fields are never refreshed. -/
theorem read_tree_buffered_complete (context : ReaderContext) (depth leaves : Nat)
    (positive : 0<leaves) (room : leaves≤2^depth) (st : ReaderState)
    (delimiter : Byte) (suffix : List BiosKey) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13))
    (input : Buffered (PrintAliasInput.treeBytes depth leaves) st delimiter suffix) :
    ∃ out pointer events,ReadCost context st out pointer events (11*leaves-9) ∧
      out.pending=delimiter ∧ out.eval.world.keys=suffix ∧
      out.eval.data.next=st.eval.data.next+(2*leaves-2) ∧ NotClosing st ∧
      Shape leaves st.eval.data.next pointer ∧
      out.records=(internName [65] st.records st.finish).records ∧
      out.finish=(internName [65] st.records st.finish).finish := by
  induction depth generalizing leaves st delimiter suffix with
  | zero =>
    have one : leaves=1 := by simp only [Nat.pow_zero] at room;omega
    subst leaves
    simpa only [PrintAliasInput.treeBytes,show 11*1-9=2 from rfl,
      show 2*1-2=0 from rfl,Nat.add_zero,Shape,ite_eq_left (show 1≤1 from by decide)] using read_leaf context st delimiter suffix closing nonCr input
  | succ depth ih =>
    by_cases small : leaves≤1
    · have one : leaves=1 := by omega
      subst leaves
      simpa only [PrintAliasInput.treeBytes,ite_eq_left (show 1≤1 from by decide),
        show 11*1-9=2 from rfl,show 2*1-2=0 from rfl,Nat.add_zero,Shape,ite_eq_left (show 1≤1 from by decide)] using
          read_leaf context st delimiter suffix closing nonCr input
    · have leftPositive : 0<leaves/2 := by omega
      have rightPositive : 0<leaves-leaves/2 := by omega
      have leftRoom : leaves/2≤2^depth := by rw [Nat.pow_succ] at room;omega
      have rightRoom : leaves-leaves/2≤2^depth := by rw [Nat.pow_succ] at room;omega
      obtain ⟨first,body,shape,pending,keys⟩:=input
      simp only [PrintAliasInput.treeBytes,ite_eq_right small,
        List.cons_append,List.append_assoc,List.cons.injEq] at shape
      rcases shape with ⟨rfl,rfl⟩
      obtain ⟨leftFirst,leftBody,leftShape⟩:=tree_first depth (leaves/2)
      let rightSuffix := (PrintAliasInput.treeBytes depth (leaves-leaves/2)).map key++
        key (41:Byte)::key delimiter::suffix
      let leftRemaining := leftBody.map key++key (32:Byte)::rightSuffix
      have openingInput : st.eval.world.keys=key leftFirst::leftRemaining := by
        simpa [leftShape,List.map_append,List.append_assoc,rightSuffix,leftRemaining] using keys
      let opening : TokenScanResult := ⟨[40],normalizeEchoByte (key leftFirst).ascii,
        key leftFirst,leftRemaining,1⟩
      have scanned : scanToken st.pending [] st.eval.world.keys=some opening := by
        rw [openingInput,pending]
        exact OriginalReadWords.scan_punctuation 40 (key leftFirst) leftRemaining (by decide) (by decide)
      let leftStart := scanState context st opening
      have leftInput : Buffered (PrintAliasInput.treeBytes depth (leaves/2)) leftStart 32 rightSuffix := by
        refine ⟨leftFirst,leftBody,leftShape,?_,rfl⟩
        change normalizeEchoByte leftFirst=leftFirst
        have firstKind := tree_first_kind leftShape
        rcases firstKind with rfl | rfl <;> decide
      obtain ⟨leftOut,leftPtr,leftEvents,leftRead,leftPending,leftKeys,leftNext,leftNotClose,leftRoot,leftNames,leftFinish⟩ :=
        ih (leaves/2) leftPositive leftRoom leftStart 32 rightSuffix (by decide) (by decide) leftInput
      obtain ⟨rightFirst,rightBody,rightShape⟩:=tree_first depth (leaves-leaves/2)
      let rightRemaining := rightBody.map key++key (41:Byte)::key delimiter::suffix
      have rightInput : leftOut.eval.world.keys=key rightFirst::rightRemaining := by
        simpa [rightSuffix,rightRemaining,rightShape] using leftKeys
      let rightStart := advance context leftOut (key rightFirst) rightRemaining
      have rightBuffered : Buffered (PrintAliasInput.treeBytes depth (leaves-leaves/2)) rightStart 41
          (key delimiter::suffix) := by
        refine ⟨rightFirst,rightBody,rightShape,?_,rfl⟩
        change normalizeEchoByte rightFirst=rightFirst
        have firstKind := tree_first_kind rightShape
        rcases firstKind with rfl | rfl <;> decide
      obtain ⟨rightOut,rightPtr,rightEvents,rightRead,rightPending,rightKeys,rightNext,rightNotClose,rightRoot,rightNames,rightFinish⟩ :=
        ih (leaves-leaves/2) rightPositive rightRoom rightStart 41 (key delimiter::suffix)
          (by decide) (by decide) rightBuffered
      have rightSource := OriginalReadCompose.read_after_space context leftOut (key rightFirst) rightRemaining
        (by rw [leftPending];decide) rightInput rightRead
      have rightNotClosing : NotClosing leftOut := by
        intro result found
        have more : tokenDecisionTarget leftOut.pending (normalizeEchoByte (key rightFirst).ascii)=88 := by
          simp [leftPending,tokenDecisionTarget]
        rw [rightInput,scan_token_more _ _ _ _ more] at found
        simp only [appendTokenByte,leftPending,show (32:Byte).toNat≤32 from by decide,ite_eq_left] at found
        change (scanToken rightStart.pending [] rightStart.eval.world.keys).map
          (fun result=>{result with consumed:=result.consumed+1})=some result at found
        cases childScan : scanToken rightStart.pending [] rightStart.eval.world.keys with
        | none => simp [childScan] at found
        | some child =>
          have same : {child with consumed:=child.consumed+1}=result := by simpa [childScan] using found
          simpa only [←same] using rightNotClose child childScan
      let closedResult : TokenScanResult := ⟨[BitVec.ofNat 8 41],normalizeEchoByte (key delimiter).ascii,key delimiter,suffix,1⟩
      let closed := scanState context rightOut closedResult
      have nilSource := OriginalReadCompose.list_close context rightOut (key delimiter) suffix rightPending rightKeys
      have tailSource := OriginalReadCompose.list_cons_from_read context rightSource nilSource rightNotClosing
      have listSource := OriginalReadCompose.list_cons_from_read context leftRead tailSource leftNotClose
      have treeSource := ReadCost.token scanned (ReadObjectCost.opening listSource)
      let out := allocState (allocState closed rightPtr (.atom 0)) leftPtr (.cell closed.eval.data.next)
      have cost : 1+(1+(2+(11*(leaves/2)-9)+(2+((11*(leaves-leaves/2)-9)+1)+2)))=11*leaves-9 := by omega
      refine ⟨out,.cell (closed.eval.data.next+1),
        scanEvents context st opening++(leftEvents++(keyEvents context (key rightFirst)++
          rightEvents++scanEvents context rightOut closedResult)),?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa only [opening,closedResult,cost,out,closed,allocState,AssemblyLisp.alloc,Lisp.alloc,scanState] using treeSource
      · change normalizeEchoByte delimiter=delimiter
        simp [normalizeEchoByte,nonCr]
      · rfl
      · change rightOut.eval.data.next+1+1=st.eval.data.next+(2*leaves-2)
        have firstNext : leftStart.eval.data.next=st.eval.data.next := rfl
        have secondNext : rightStart.eval.data.next=leftOut.eval.data.next := rfl
        omega
      · exact scan_not_closing scanned (by change [(40:Byte)]≠[BitVec.ofNat 8 41];decide)
      · simp only [Shape,ite_eq_right small]
        apply congrArg Ptr.cell
        change rightOut.eval.data.next+1=st.eval.data.next+(2*leaves-3)
        have firstNext : leftStart.eval.data.next=st.eval.data.next := rfl
        have secondNext : rightStart.eval.data.next=leftOut.eval.data.next := rfl
        omega
      · change rightOut.records=(internName [65] st.records st.finish).records
        change rightOut.records=(internName [65] leftOut.records leftOut.finish).records at rightNames
        change leftOut.records=(internName [65] st.records st.finish).records at leftNames
        change leftOut.finish=(internName [65] st.records st.finish).finish at leftFinish
        rw [rightNames,leftNames,leftFinish,intern_again]
      · change rightOut.finish=(internName [65] st.records st.finish).finish
        change rightOut.finish=(internName [65] leftOut.records leftOut.finish).finish at rightFinish
        change leftOut.records=(internName [65] st.records st.finish).records at leftNames
        change leftOut.finish=(internName [65] st.records st.finish).finish at leftFinish
        rw [rightFinish,leftNames,leftFinish,intern_again]

/-- The original public tree interface is the projection of the complete
    certificate, including the original source name-table result. -/
theorem read_tree_buffered (context : ReaderContext) (depth leaves : Nat)
    (positive : 0<leaves) (room : leaves≤2^depth) (st : ReaderState)
    (delimiter : Byte) (suffix : List BiosKey) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13))
    (input : Buffered (PrintAliasInput.treeBytes depth leaves) st delimiter suffix) :
    ∃ out pointer events,ReadCost context st out pointer events (11*leaves-9) ∧
      out.pending=delimiter ∧ out.eval.world.keys=suffix ∧
      out.eval.data.next=st.eval.data.next+(2*leaves-2) ∧ NotClosing st ∧
      Shape leaves st.eval.data.next pointer := by
  obtain ⟨out,pointer,events,read,pending,tail,next,notClosing,root,names,finish⟩:=
    read_tree_buffered_complete context depth leaves positive room st delimiter suffix closing nonCr input
  exact ⟨out,pointer,events,read,pending,tail,next,notClosing,root⟩

/-- The whitespace-entry certificate additionally retains the exact name
    table/frontier from a single intern of A, plus the non-closing first token. -/
theorem read_tree_from_space_complete (context : ReaderContext) (depth leaves : Nat)
    (positive : 0<leaves) (room : leaves≤2^depth) (st : ReaderState)
    (delimiter : Byte) (suffix : List BiosKey) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13)) (space : st.pending.toNat≤32)
    (input : st.eval.world.keys=(PrintAliasInput.treeBytes depth leaves).map key++key delimiter::suffix) :
    ∃ out pointer events,ReadCost context st out pointer events (11*leaves-8) ∧
      out.pending=delimiter ∧ out.eval.world.keys=suffix ∧
      out.eval.data.next=st.eval.data.next+(2*leaves-2) ∧
      Shape leaves st.eval.data.next pointer ∧ NotClosing st ∧
      out.records=(internName [65] st.records st.finish).records ∧
      out.finish=(internName [65] st.records st.finish).finish := by
  obtain ⟨first,body,shape⟩:=tree_first depth leaves
  let remaining := body.map key++key delimiter::suffix
  have keys : st.eval.world.keys=key first::remaining := by simpa [shape,remaining] using input
  let start := advance context st (key first) remaining
  have buffered : Buffered (PrintAliasInput.treeBytes depth leaves) start delimiter suffix := by
    refine ⟨first,body,shape,?_,rfl⟩
    change normalizeEchoByte first=first
    rcases tree_first_kind shape with rfl | rfl <;> decide
  obtain ⟨out,pointer,events,read,pending,tail,next,notClosing,root,names,finish⟩:=
    read_tree_buffered_complete context depth leaves positive room start delimiter suffix closing nonCr buffered
  have source := OriginalReadCompose.read_after_space context st (key first) remaining space keys read
  have cost : (11*leaves-9)+1=11*leaves-8 := by omega
  refine ⟨out,pointer,keyEvents context (key first)++events,?_,pending,tail,?_,?_,?_,names,finish⟩
  · simpa only [cost] using source
  · exact next
  · exact root
  · intro result found
    have more : tokenDecisionTarget st.pending (normalizeEchoByte (key first).ascii)=88 := by
      simp [tokenDecisionTarget,space]
    rw [keys,scan_token_more _ _ _ _ more] at found
    simp only [appendTokenByte,ite_eq_left space] at found
    change (scanToken start.pending [] start.eval.world.keys).map
      (fun result=>{result with consumed:=result.consumed+1})=some result at found
    cases childScan : scanToken start.pending [] start.eval.world.keys with
    | none => simp [childScan] at found
    | some child =>
      have same : {child with consumed:=child.consumed+1}=result := by simpa [childScan] using found
      simpa only [←same] using notClosing child childScan

/-- The whitespace entry adds exactly one tick and ordered BIOS prefix to
    the generic buffered tree proof. The full serialized tree is consumed and
    its delimiter is retained, for an arbitrary original state and tail. -/
theorem read_tree_from_space (context : ReaderContext) (depth leaves : Nat)
    (positive : 0<leaves) (room : leaves≤2^depth) (st : ReaderState)
    (delimiter : Byte) (suffix : List BiosKey) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13)) (space : st.pending.toNat≤32)
    (input : st.eval.world.keys=(PrintAliasInput.treeBytes depth leaves).map key++key delimiter::suffix) :
    ∃ out pointer events,ReadCost context st out pointer events (11*leaves-8) ∧
      out.pending=delimiter ∧ out.eval.world.keys=suffix ∧
      out.eval.data.next=st.eval.data.next+(2*leaves-2) ∧
      Shape leaves st.eval.data.next pointer := by
  obtain ⟨first,body,shape⟩:=tree_first depth leaves
  let remaining := body.map key++key delimiter::suffix
  have keys : st.eval.world.keys=key first::remaining := by simpa [shape,remaining] using input
  let start := advance context st (key first) remaining
  have buffered : Buffered (PrintAliasInput.treeBytes depth leaves) start delimiter suffix := by
    refine ⟨first,body,shape,?_,rfl⟩
    change normalizeEchoByte first=first
    rcases tree_first_kind shape with rfl | rfl <;> decide
  obtain ⟨out,pointer,events,read,pending,tail,next,notClosing,root⟩:=
    read_tree_buffered context depth leaves positive room start delimiter suffix closing nonCr buffered
  have source := OriginalReadCompose.read_after_space context st (key first) remaining space keys read
  have cost : (11*leaves-9)+1=11*leaves-8 := by omega
  refine ⟨out,pointer,keyEvents context (key first)++events,?_,pending,tail,?_,?_⟩
  · simpa only [cost] using source
  · exact next
  · exact root

/-- Apply the generic proof to the complete5000-leaf payload, from any
    original buffered state and BIOS suffix. Root is start+9997, frontier
    start+9998 and source cost54991; no large concrete computation is used. -/
theorem read_tree_5000 (context : ReaderContext) (st : ReaderState)
    (delimiter : Byte) (suffix : List BiosKey) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13))
    (input : Buffered (PrintAliasInput.treeBytes 16 5000) st delimiter suffix) :
    ∃ out events,ReadCost context st out (.cell (st.eval.data.next+9997)) events 54991 ∧
      out.pending=delimiter ∧ out.eval.world.keys=suffix ∧
      out.eval.data.next=st.eval.data.next+9998 := by
  obtain ⟨out,pointer,events,read,pending,tail,next,notClosing,root⟩ :=
    read_tree_buffered context 16 5000 (by decide) (by decide) st delimiter suffix closing nonCr input
  have rootEq : pointer=.cell (st.eval.data.next+9997) := root
  subst pointer
  exact ⟨out,events,read,pending,tail,next⟩

end SectorLisp.WasmBridge.OriginalReadTree
#print axioms SectorLisp.WasmBridge.OriginalReadTree.tree_first
#print axioms SectorLisp.WasmBridge.OriginalReadTree.read_tree_buffered

#print axioms SectorLisp.WasmBridge.OriginalReadTree.tree_first_kind
#print axioms SectorLisp.WasmBridge.OriginalReadTree.read_tree_from_space
#print axioms SectorLisp.WasmBridge.OriginalReadTree.read_tree_5000

#print axioms SectorLisp.WasmBridge.OriginalReadTree.intern_again
#print axioms SectorLisp.WasmBridge.OriginalReadTree.read_tree_buffered_complete

#print axioms SectorLisp.WasmBridge.OriginalReadTree.read_tree_from_space_complete
