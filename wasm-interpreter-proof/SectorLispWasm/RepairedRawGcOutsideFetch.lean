import SectorLispWasm.RepairedRawGcAtomicFetch
import SectorLispWasm.RepairedRawEvaluationState

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader SlispCompiler.Wasm

/-- An atomic field is unchanged by any permutation inside this interval when
    its typed pointer lies outside it. Allocation or liveness is not asserted. -/
def OutsidePtr (mark next : Nat) : Ptr → Prop
  | .atom _ => True
  | .cell address => address<mark ∨ next≤address

def FetchAtomicOutside (mark next : Nat) (argument p q : Ptr) : Prop :=
  match argument with
  | .cell _ => True
  | .atom _ => OutsidePtr mark next p ∧ OutsidePtr mark next q

/-- Every old pointer is outside; outside pointers may also be dangling cells
    at or beyond the compacted frontier. The converse is not assumed. -/
theorem old_pointer_outside {mark next : Nat} {pointer : Ptr} (old : OldPtr mark pointer) :
    OutsidePtr mark next pointer := by
  cases pointer with
  | atom => trivial
  | cell => exact Or.inl old

theorem fetch_atomic_old_outside {mark next : Nat} {argument p q : Ptr}
    (old : FetchAtomicOld mark argument p q) : FetchAtomicOutside mark next argument p q := by
  cases argument with
  | cell => trivial
  | atom => exact ⟨old_pointer_outside old.1,old_pointer_outside old.2⟩

/-- Fixedness follows from the actual permutation interval, even when an
    outside cell has never been allocated. Width alone is not a premise. -/
theorem relocate_outside_pointer {shape : Shape} (left right : Plan shape) (mark : Nat)
    {pointer : Ptr} (outside : OutsidePtr mark (mark+shape.cells) pointer) :
    mapPtr (relocate left right mark) pointer=pointer := by
  cases pointer with
  | atom => rfl
  | cell address =>
    change Ptr.cell (relocate left right mark address)=Ptr.cell address
    rw [relocate_outside left right mark address outside]

/-- The two actual compacted frontiers give the interval for a selected atomic
    pair. Both old and dangling-above-frontier pointers are retained; cell
    arguments use the heap relation without any atomic duty. -/
theorem relocate_selected_fetch_outside {shape : Shape} {left right : Plan shape} {mark : Nat}
    {st : AssemblyLisp.EvalState} {leftHeap rightHeap : Heap} {leftNext rightNext : Nat}
    (count : leftNext=mark+shape.cells)
    (fields : ∀ address p q, leftHeap address=some (p,q) ↔
      rightHeap (relocate left right mark address)=
        some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q))
    {argument p q : Ptr}
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) argument=some (p,q))
    (selected : FetchAtomicOutside mark leftNext argument p q) :
    AssemblyLisp.fetch (AssemblyLisp.collect st rightHeap rightNext)
      (mapPtr (relocate left right mark) argument)=
      some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q) := by
  cases argument with
  | cell address => exact (fields address p q).1 found
  | atom symbol =>
    change OutsidePtr mark leftNext p ∧ OutsidePtr mark leftNext q at selected
    rw [count] at selected
    change st.atomicFields symbol=some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q)
    rw [relocate_outside_pointer left right mark selected.1,relocate_outside_pointer left right mark selected.2]
    exact found

/-- A decoded raw word lies outside the cell interval or in the atom region.
    These are bounds on the actual unsigned load, not a liveness assumption. -/
def WordOutside (mark next word : Nat) : Prop :=
  word<32768 ∨ word<32768+4*mark ∨ 32768+4*next≤word

/-- The numeric condition is equivalent to typed fixedness outside the interval
    for every decoder-admitted word, including dangling cells. -/
theorem decoded_pointer_outside {mark next word : Nat} {pointer : Ptr}
    (decoded : decodePointer word=some pointer) :
    WordOutside mark next word ↔ OutsidePtr mark next pointer := by
  obtain ⟨encoded,same⟩ := decoded_word_identity decoded
  cases pointer with
  | atom symbol =>
    change symbol<32768 at encoded
    change symbol=word at same
    constructor
    · intro; trivial
    · intro; exact Or.inl (by omega)
  | cell address =>
    change 32768+4*address=word at same
    change (word<32768 ∨ word<32768+4*mark ∨ 32768+4*next≤word) ↔
      (address<mark ∨ next≤address)
    omega

/-- Exact selected raw halfword conditions are sufficient and necessary for
    the outside-pointer pair duty; the original decoder/domain is retained. -/
theorem raw_fields_outside_iff {view : Nat → X86.Byte} {symbol mark next : Nat} {p q : Ptr}
    (found : rawFields view symbol=some (p,q)) :
    (WordOutside mark next (sourceHalf view symbol).toNat ∧
      WordOutside mark next (sourceHalf view (symbol+2)).toNat) ↔
    OutsidePtr mark next p ∧ OutsidePtr mark next q := by
  obtain ⟨_,head,tail⟩ := (raw_fields_iff view symbol p q).mp found
  exact and_congr (decoded_pointer_outside head) (decoded_pointer_outside tail)

def FetchWordsOutside (view : Nat → X86.Byte) (mark next : Nat) : Ptr → Prop
  | .cell _ => True
  | .atom symbol => WordOutside mark next (sourceHalf view symbol).toNat ∧
      WordOutside mark next (sourceHalf view (symbol+2)).toNat

/-- Actual raw record coherence and selected source loads derive the typed duty
    from their numeric bounds. No target fetch or unchanged-field oracle occurs. -/
theorem raw_selected_fields_outside {st : AssemblyLisp.EvalState} {view : Nat → X86.Byte}
    {mark next frontier : Nat} {heap : Heap} {argument p q : Ptr}
    (coherent : st.atomicFields=rawFields view)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st heap frontier) argument=some (p,q))
    (words : FetchWordsOutside view mark next argument) :
    FetchAtomicOutside mark next argument p q := by
  cases argument with
  | cell => trivial
  | atom symbol =>
    change st.atomicFields symbol=some (p,q) at found
    rw [coherent] at found
    exact (raw_fields_outside_iff found).mp words

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.old_pointer_outside
#print axioms SectorLisp.WasmBridge.RawGcBoundary.fetch_atomic_old_outside
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_outside_pointer
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_selected_fetch_outside
#print axioms SectorLisp.WasmBridge.RawGcBoundary.decoded_pointer_outside
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_fields_outside_iff
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_selected_fields_outside
