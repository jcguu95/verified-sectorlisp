import SectorLisp.X86.GcCollection
import SectorLisp.X86.SymbolRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The complete collection byte frame preserves the entire symbol table,
including interned names beyond the fixed 512-byte image. -/
theorem gc_collection_symbol_table {st out : State} {names : SymbolNames}
    {symbolEnd mark finalNext depth : Nat}
    (table : SymbolTableRep st names symbolEnd)
    (frame : ∀ address, CollectionOutside st mark finalNext depth address →
      out.memory address = st.memory address)
    (segments : out.segments = st.segments) (ds : st.segments .ds = 0x7c0)
    (symbols : symbolEnd ≤ (st.regs .sp).toNat-4*depth) :
    SymbolTableRep out names symbolEnd := by
  intro offset name found
  obtain ⟨inside,represented⟩ := table offset name found
  refine ⟨inside,symbolName_frame represented ?_⟩
  intro i upper
  exact gc_collection_frame_symbol_byte (offset := offset+i)
    frame segments ds symbols (by omega)

/-- Concrete heap unfolding and concrete symbol bytes together decode a
named Lisp result. This relation does not replace the heap-aware semantics. -/
def NamedRepresentation (st : State) (h : Heap) (names : SymbolNames)
    (symbolEnd : Nat) (p : Ptr) (named : NamedValue) : Prop :=
  SymbolTableRep st names symbolEnd ∧
  ∃ value, Represents h p value ∧ NamesValue names value named

/-- Compose the result and byte-frame conclusions of the actual collection
theorem to obtain the same named Lisp value at the exact relocated pointer. -/
theorem gc_collection_named_result {st out : State} {src dst : Heap}
    {names : SymbolNames} {symbolEnd mark finalNext depth : Nat}
    {p q : Ptr} {value : Value} {named : NamedValue}
    (table : SymbolTableRep st names symbolEnd)
    (source : Represents src p value) (decoded : NamesValue names value named)
    (result : Represents dst q value)
    (frame : ∀ address, CollectionOutside st mark finalNext depth address →
      out.memory address = st.memory address)
    (segments : out.segments = st.segments) (ds : st.segments .ds = 0x7c0)
    (symbols : symbolEnd ≤ (st.regs .sp).toNat-4*depth) :
    NamedRepresentation st src names symbolEnd p named ∧
    NamedRepresentation out dst names symbolEnd q named := by
  exact ⟨⟨table,value,source,decoded⟩,
    ⟨gc_collection_symbol_table table frame segments ds symbols,value,result,decoded⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_collection_symbol_table
#print axioms SectorLisp.X86.gc_collection_named_result
