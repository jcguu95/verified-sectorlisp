import SectorLisp.X86.InitialSymbols

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- The stronger representation needed by actual Intern: nonempty names are
consecutive NUL-delimited records, followed by an empty record at the frontier.
Duplicate spellings are allowed; the ordered list retains first-match meaning.
This is a RAM representation, not an assumed Intern execution or result. -/
structure SymbolScanRep (st : State) (start : Nat) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  chain : initialSymbolChain start records finish = true
  names : ∀ offset name, (offset,name) ∈ records → SymbolName st offset name ∧ name ≠ []
  terminal : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 finish)) = 0
  bounded : finish < 32768

theorem symbol_scan_chain_bound {start finish : Nat} {records : List (Nat × List Byte)}
    (chain : initialSymbolChain start records finish = true) : start ≤ finish := by
  induction records generalizing start with
  | nil =>
    have same : start = finish := by simpa only [initialSymbolChain,beq_iff_eq] using chain
    omega
  | cons entry rest ih =>
    rcases entry with ⟨offset,name⟩
    have parsed : offset = start ∧ initialSymbolChain (start+name.length+1) rest finish = true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using chain
    have later := ih parsed.2
    omega

/-- Contiguity derives the address interval of every record, including its
NUL. This prevents treating arbitrary name-table offsets as a searchable chain. -/
theorem symbol_scan_record_bounds {start finish : Nat} {records : List (Nat × List Byte)}
    (chain : initialSymbolChain start records finish = true) {offset : Nat} {name : List Byte}
    (member : (offset,name) ∈ records) : start ≤ offset ∧ offset+name.length < finish := by
  induction records generalizing start with
  | nil => simp at member
  | cons entry rest ih =>
    rcases entry with ⟨headOffset,headName⟩
    have parsed : headOffset = start ∧ initialSymbolChain (start+headName.length+1) rest finish = true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using chain
    rcases List.mem_cons.mp member with same | laterMember
    · have tailBound := symbol_scan_chain_bound parsed.2
      have offsetEq := congrArg Prod.fst same
      have nameEq := congrArg Prod.snd same
      change offset = headOffset at offsetEq
      change name = headName at nameEq
      rw [offsetEq,nameEq]
      omega
    · have later := ih parsed.2 laterMember
      constructor <;> omega

/-- The actual scan representation implies the existing weaker name-table
representation used in GC frame proofs. The converse is not assumed. -/
theorem symbol_scan_to_table {st : State} {start finish : Nat} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep st start records finish) :
    SymbolTableRep st (fun offset => lookupInitialOffset offset records) finish := by
  intro offset name found
  have member := lookup_initial_offset_member found
  exact ⟨(symbol_scan_record_bounds scan.chain member).2,(scan.names offset name member).1⟩

/-- The complete pinned image supplies the initial contiguous scan, including
the terminal empty record at471. RuntimeCodeLoaded alone does not supply that
writable terminal byte. No reader reachability or Intern result is claimed. -/
theorem image_initial_symbol_scan_rep {st : State} (loaded : CodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) :
    SymbolScanRep st 0 initialSymbolRecords 471 := by
  refine ⟨initial_symbol_chain_exact,?_,image_initial_symbol_empty loaded cs ds,by decide⟩
  intro offset name member
  rcases List.mem_map.mp member with ⟨symbol,_,entry⟩
  have offsetEq := congrArg Prod.fst entry
  have nameEq := congrArg Prod.snd entry
  change initialSymbolOffset symbol = offset at offsetEq
  change initialSymbolName symbol = name at nameEq
  rw [← offsetEq,← nameEq]
  refine ⟨runtime_initial_symbol_name (runtimeCode_of_image loaded) cs ds symbol,?_⟩
  cases symbol <;> decide

/-- Physical preservation of the bounded symbol prefix transports the entire
scan representation, including every internal NUL and the terminal empty
record. A caller must derive these bytes from actual stores or an I/O ABI. -/
theorem symbol_scan_frame {before out : State} {start finish : Nat} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep before start records finish)
    (frame : ∀ offset : Nat, offset ≤ finish →
      out.memory (physical (out.segments .ds) (BitVec.ofNat 16 offset)) =
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset))) :
    SymbolScanRep out start records finish := by
  refine ⟨scan.chain,?_,(frame finish (Nat.le_refl _)).trans scan.terminal,scan.bounded⟩
  intro offset name member
  have represented := scan.names offset name member
  refine ⟨symbolName_frame represented.1 ?_,represented.2⟩
  intro i inside
  have bound := (symbol_scan_record_bounds scan.chain member).2
  exact frame (offset+i) (by omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.symbol_scan_chain_bound
#print axioms SectorLisp.X86.symbol_scan_record_bounds
#print axioms SectorLisp.X86.symbol_scan_to_table
#print axioms SectorLisp.X86.image_initial_symbol_scan_rep
#print axioms SectorLisp.X86.symbol_scan_frame
