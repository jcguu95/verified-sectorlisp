import SectorLispWasm.ReadCostProperties

namespace SectorLisp.WasmBridge.OriginalReadCompute
open X86 AssemblyReader

/-- A finite representation of the ORIGINAL reader state. Echo chunks are
    accumulated in reverse order, avoiding repeated materialization of the
    entire BIOS transcript. Atomic fields stay fixed throughout original READ. -/
structure State where
  cells : List (Nat × Cell)
  next : Nat
  records : List (Nat × List Byte)
  finish : Nat
  cache : Word
  pending : Byte
  keys : List BiosKey
  echoes : List (List TeletypeRequest)

def heap : List (Nat × Cell) → Heap
  | [] => fun _ => none
  | (address,pair)::rest => write (heap rest) address pair

def source (fields : Nat → Option Cell) (st : State) : ReaderState :=
  ⟨⟨⟨heap st.cells,st.next⟩,fields,st.cache,⟨st.keys,st.echoes.reverse.flatten⟩⟩,
    st.records,st.finish,st.pending⟩

def scan (context : ReaderContext) (st : State) (result : TokenScanResult) : State :=
  {st with
    cache:=result.cache.word
    pending:=result.pending
    keys:=result.remaining
    echoes:=(st.keys.take result.consumed).flatMap (keyRequests context)::st.echoes}

def intern (st : State) (token : List Byte) : State :=
  let named:=internName token st.records st.finish
  {st with cache:=BitVec.ofNat 16 (token.length+1),records:=named.records,finish:=named.finish}

def alloc (st : State) (head tail : Ptr) : State :=
  {st with cells:=(st.next,(head,tail))::st.cells,next:=st.next+1}

theorem source_scan (context : ReaderContext) (fields : Nat → Option Cell)
    (st : State) (result : TokenScanResult) :
    source fields (scan context st result)=scanState context (source fields st) result := by
  simp [source,scan,scanState,scanRequests,List.reverse_cons,List.flatten_append]

theorem source_intern (fields : Nat → Option Cell) (st : State) (token : List Byte) :
    source fields (intern st token)=internState (source fields st) token := by
  rfl

theorem source_alloc (fields : Nat → Option Cell) (st : State) (head tail : Ptr) :
    source fields (alloc st head tail)=allocState (source fields st) head tail := by
  rfl

structure Output where
  state : State
  pointer : Ptr
  cost : Nat

mutual
  /-- Fuel bounds recursion depth, not source ticks. Successful results always
      produce the exact original finite READ relation, with its source cost. -/
  def read (context : ReaderContext) : Nat → State → Option Output
    | 0,_ => none
    | fuel+1,st =>
      match scanToken st.pending [] st.keys with
      | none => none
      | some result =>
        match object context fuel result.token (scan context st result) with
        | none => none
        | some out => some {out with cost:=result.consumed+out.cost}

  def object (context : ReaderContext) : Nat → List Byte → State → Option Output
    | 0,_,_ => none
    | fuel+1,token,st =>
      if token=[40] then
        match list context fuel st with
        | none => none
        | some out => some {out with cost:=1+out.cost}
      else if token=[] then none
      else some ⟨intern st token,.atom (internName token st.records st.finish).symbol,1⟩

  def list (context : ReaderContext) : Nat → State → Option Output
    | 0,_ => none
    | fuel+1,st =>
      match scanToken st.pending [] st.keys with
      | none => none
      | some result =>
        if result.token=[41] then
          some ⟨scan context st result,.atom 0,1+result.consumed⟩
        else
          match object context fuel result.token (scan context st result) with
          | none => none
          | some head =>
            match list context fuel head.state with
            | none => none
            | some tail => some ⟨alloc tail.state head.pointer tail.pointer,
                .cell tail.state.next,2+result.consumed+head.cost+tail.cost⟩
end

/-- Computational success proves the ORIGINAL mutually inductive READ cost
    relations, including the full heap, frozen fields, cache, names, queue and
    ordered BIOS observations. No source run or machine execution is assumed. -/
theorem sound (context : ReaderContext) (fields : Nat → Option Cell) (fuel : Nat) :
    (∀ st out, read context fuel st=some out → ∃ events,
      ReadCost context (source fields st) (source fields out.state) out.pointer events out.cost) ∧
    (∀ token st out, object context fuel token st=some out → ∃ events,
      ReadObjectCost context token (source fields st) (source fields out.state) out.pointer events out.cost) ∧
    (∀ st out, list context fuel st=some out → ∃ events,
      ReadListCost context (source fields st) (source fields out.state) out.pointer events out.cost) := by
  induction fuel with
  | zero =>
    constructor
    · intro st out run; simp [read] at run
    constructor
    · intro token st out run; simp [object] at run
    · intro st out run; simp [list] at run
  | succ fuel ih =>
    constructor
    · intro st out run
      cases scanned : scanToken st.pending [] st.keys with
      | none => simp [read,scanned] at run
      | some result =>
        cases child : object context fuel result.token (scan context st result) with
        | none => simp [read,scanned,child] at run
        | some output =>
          simp only [read,scanned,child,Option.some.injEq] at run
          subst out
          obtain ⟨events,parsed⟩:=ih.2.1 _ _ _ child
          rw [source_scan] at parsed
          exact ⟨_,ReadCost.token scanned parsed⟩
    constructor
    · intro token st out run
      by_cases opening : token=[40]
      · subst token
        cases child : list context fuel st with
        | none => simp [object,child] at run
        | some output =>
          simp only [object,if_pos rfl,ite_true,child,Option.some.injEq] at run
          subst out
          obtain ⟨events,parsed⟩:=ih.2.2 _ _ child
          exact ⟨_,ReadObjectCost.opening parsed⟩
      · by_cases empty : token=[]
        · simp [object,opening,empty] at run
        · simp only [object,if_neg opening,if_neg empty,Option.some.injEq] at run
          subst out
          refine ⟨[],?_⟩
          rw [source_intern]
          exact ReadObjectCost.atom opening empty
    · intro st out run
      cases scanned : scanToken st.pending [] st.keys with
      | none => simp [list,scanned] at run
      | some result =>
        by_cases closing : result.token=[41]
        · simp only [list,scanned,if_pos closing,Option.some.injEq] at run
          subst out
          rw [source_scan]
          exact ⟨_,ReadListCost.nil scanned closing⟩
        · cases headRun : object context fuel result.token (scan context st result) with
          | none =>
            simp only [list,scanned,if_neg closing,headRun] at run
            cases run
          | some head =>
            cases tailRun : list context fuel head.state with
            | none =>
              simp only [list,scanned,if_neg closing,headRun,tailRun] at run
              cases run
            | some tail =>
              simp only [list,scanned,if_neg closing,headRun,tailRun,Option.some.injEq] at run
              subst out
              obtain ⟨headEvents,headSource⟩:=ih.2.1 _ _ _ headRun
              obtain ⟨tailEvents,tailSource⟩:=ih.2.2 _ _ tailRun
              rw [source_scan] at headSource
              rw [source_alloc]
              exact ⟨_,ReadListCost.cons scanned closing headSource tailSource⟩

theorem read_sound (context : ReaderContext) (fields : Nat → Option Cell)
    {fuel : Nat} {st out : State} {pointer : Ptr} {cost : Nat}
    (run : read context fuel st=some ⟨out,pointer,cost⟩) :
    ∃ events, ReadCost context (source fields st) (source fields out) pointer events cost :=
  (sound context fields fuel).1 _ _ run

end SectorLisp.WasmBridge.OriginalReadCompute
#print axioms SectorLisp.WasmBridge.OriginalReadCompute.source_scan
#print axioms SectorLisp.WasmBridge.OriginalReadCompute.source_intern
#print axioms SectorLisp.WasmBridge.OriginalReadCompute.source_alloc
#print axioms SectorLisp.WasmBridge.OriginalReadCompute.sound
#print axioms SectorLisp.WasmBridge.OriginalReadCompute.read_sound
