import SectorLisp.AssemblyPrintRegisterFrame

namespace SectorLisp.AssemblyPrinter

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

mutual
  /-- Finite PRINT semantics annotated with a caller-relative stack-byte
budget. This relation contains no machine execution or firmware oracle. -/
  inductive PrintObjectBudget (context : PrintContext) (semantic : AssemblyLisp.EvalState)
      (names : SymbolNames) : Ptr → PrintRegisters → PrintRegisters → List TeletypeRequest → Nat → Prop where
    | atom {offset name registers} : names offset=some name → (∀ byte ∈ name, byte ≠ 0) →
        PrintObjectBudget context semantic names (.atom offset) registers
          (nameRegisters name registers) (nameRequests context name) 8
    | cons {address registers out requests reserve} :
        PrintListBudget context semantic names address (BitVec.ofNat 8 40) registers out requests reserve →
        PrintObjectBudget context semantic names (.cell address) registers out requests reserve

  /-- A head call adds four bytes for saved CDR and return131. Cons-tail
iteration reuses SP; a dotted atom call adds two bytes for return145. Maxima
retain both nested-head and subsequent-tail resource requirements. -/
  inductive PrintListBudget (context : PrintContext) (semantic : AssemblyLisp.EvalState)
      (names : SymbolNames) : Nat → Byte → PrintRegisters → PrintRegisters → List TeletypeRequest → Nat → Prop where
    | proper {address head marker registers middle headRequests headReserve} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.atom 0) →
        PrintObjectBudget context semantic names head (putCharacter registers marker) middle headRequests headReserve →
        PrintListBudget context semantic names address marker registers
          (putCharacter middle (BitVec.ofNat 8 41))
          (characterRequests context marker++headRequests++characterRequests context (BitVec.ofNat 8 41))
          (headReserve+4)
    | cons {address head tailAddress marker registers middle out headRequests tailRequests headReserve tailReserve} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.cell tailAddress) →
        PrintObjectBudget context semantic names head (putCharacter registers marker) middle headRequests headReserve →
        PrintListBudget context semantic names tailAddress (BitVec.ofNat 8 32) middle out tailRequests tailReserve →
        PrintListBudget context semantic names address marker registers out
          (characterRequests context marker++headRequests++tailRequests) (max (headReserve+4) tailReserve)
    | dotted {address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve} :
        AssemblyLisp.fetch semantic (.cell address)=some (head,.atom tailOffset) → tailOffset ≠ 0 →
        PrintObjectBudget context semantic names head (putCharacter registers marker) middle headRequests headReserve →
        PrintObjectBudget context semantic names (.atom tailOffset)
          (putCharacter middle (BitVec.ofNat 8 249)) tailOut tailRequests tailReserve →
        PrintListBudget context semantic names address marker registers
          (putCharacter tailOut (BitVec.ofNat 8 41))
          (characterRequests context marker++headRequests++characterRequests context (BitVec.ofNat 8 249)++
            tailRequests++characterRequests context (BitVec.ofNat 8 41))
          (max (headReserve+4) (tailReserve+2))
end

macro "print_budget_erasure_branches" : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero
    exact PrintObject.atom lookup nonzero
  next =>
    intro address registers out requests reserve list listIH
    exact PrintObject.cons listIH
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
    exact PrintList.proper fetched printedIH
  next =>
    intro address head tailAddress marker registers middle out headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH
    exact PrintList.cons fetched printedIH remainderIH
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonzero printed remainder printedIH remainderIH
    exact PrintList.dotted fetched nonzero printedIH remainderIH
))

theorem print_object_budget_erases {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {pointer : Ptr} {registers out : PrintRegisters} {requests : List TeletypeRequest}
    {reserve : Nat} (run : PrintObjectBudget context semantic names pointer registers out requests reserve) :
    PrintObject context semantic names pointer registers out requests := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => PrintObject context semantic names pointer registers out requests)
    (motive_2 := fun address marker registers out requests reserve _ => PrintList context semantic names address marker registers out requests)
    ?_ ?_ ?_ ?_ ?_ run
  print_budget_erasure_branches

theorem print_list_budget_erases {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {registers out : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (run : PrintListBudget context semantic names address marker registers out requests reserve) :
    PrintList context semantic names address marker registers out requests := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => PrintObject context semantic names pointer registers out requests)
    (motive_2 := fun address marker registers out requests reserve _ => PrintList context semantic names address marker registers out requests)
    ?_ ?_ ?_ ?_ ?_ run
  print_budget_erasure_branches

macro "print_budget_lower_branches" : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero
    decide
  next =>
    intro address registers out requests reserve list listIH
    omega
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
    omega
  next =>
    intro address head tailAddress marker registers middle out headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH
    have left := Nat.le_max_left (headReserve+4) tailReserve
    omega
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonzero printed remainder printedIH remainderIH
    have left := Nat.le_max_left (headReserve+4) (tailReserve+2)
    omega
))

theorem print_object_budget_lower {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {pointer : Ptr} {registers out : PrintRegisters} {requests : List TeletypeRequest}
    {reserve : Nat} (run : PrintObjectBudget context semantic names pointer registers out requests reserve) : 8≤reserve := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => 8≤reserve)
    (motive_2 := fun address marker registers out requests reserve _ => 12≤reserve)
    ?_ ?_ ?_ ?_ ?_ run
  print_budget_lower_branches

theorem print_list_budget_lower {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {registers out : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (run : PrintListBudget context semantic names address marker registers out requests reserve) : 12≤reserve := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => 8≤reserve)
    (motive_2 := fun address marker registers out requests reserve _ => 12≤reserve)
    ?_ ?_ ?_ ?_ ?_ run
  print_budget_lower_branches

macro "print_budget_lifting_branches" : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero
    exact ⟨8,PrintObjectBudget.atom lookup nonzero⟩
  next =>
    intro address registers out requests list listIH
    obtain ⟨reserve,budget⟩ := listIH
    exact ⟨reserve,PrintObjectBudget.cons budget⟩
  next =>
    intro address head marker registers middle headRequests fetched printed printedIH
    obtain ⟨headReserve,headBudget⟩ := printedIH
    exact ⟨headReserve+4,PrintListBudget.proper fetched headBudget⟩
  next =>
    intro address head tailAddress marker registers middle out headRequests tailRequests
      fetched printed remainder printedIH remainderIH
    obtain ⟨headReserve,headBudget⟩ := printedIH
    obtain ⟨tailReserve,tailBudget⟩ := remainderIH
    exact ⟨max (headReserve+4) tailReserve,PrintListBudget.cons fetched headBudget tailBudget⟩
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests
      fetched nonzero printed remainder printedIH remainderIH
    obtain ⟨headReserve,headBudget⟩ := printedIH
    obtain ⟨tailReserve,tailBudget⟩ := remainderIH
    exact ⟨max (headReserve+4) (tailReserve+2),PrintListBudget.dotted fetched nonzero headBudget tailBudget⟩
))

/-- Every existing finite PRINT derivation admits some finite annotation.
The resource relation therefore does not replace semantics with a selected
fixture or exclude a finite derivation merely to ease machine refinement. -/
theorem print_object_has_budget {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {pointer : Ptr} {registers out : PrintRegisters} {requests : List TeletypeRequest}
    (run : PrintObject context semantic names pointer registers out requests) :
    ∃ reserve, PrintObjectBudget context semantic names pointer registers out requests reserve := by
  refine PrintObject.rec
    (motive_1 := fun pointer registers out requests _ => ∃ reserve, PrintObjectBudget context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests _ => ∃ reserve, PrintListBudget context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ run
  print_budget_lifting_branches

theorem print_list_has_budget {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {registers out : PrintRegisters}
    {requests : List TeletypeRequest} (run : PrintList context semantic names address marker registers out requests) :
    ∃ reserve, PrintListBudget context semantic names address marker registers out requests reserve := by
  refine PrintList.rec
    (motive_1 := fun pointer registers out requests _ => ∃ reserve, PrintObjectBudget context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests _ => ∃ reserve, PrintListBudget context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ run
  print_budget_lifting_branches

/-- The budget survives the actual AL32 correction: only DX matters before
this list's first marker, while every annotated recursive subtree is kept. -/
theorem print_list_budget_same_dx {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {original replacement out : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker original out requests reserve)
    (same : replacement.dx=original.dx) :
    PrintListBudget context semantic names address marker replacement out requests reserve := by
  have pair := put_character_same_dx marker same
  cases meaning with
  | proper fetched printed => exact .proper fetched (by rw [pair]; exact printed)
  | cons fetched printed remainder => exact .cons fetched (by rw [pair]; exact printed) remainder
  | dotted fetched nonzero printed remainder => exact .dotted fetched nonzero (by rw [pair]; exact printed) remainder

end SectorLisp.AssemblyPrinter

#print axioms SectorLisp.AssemblyPrinter.print_object_budget_erases
#print axioms SectorLisp.AssemblyPrinter.print_list_budget_erases
#print axioms SectorLisp.AssemblyPrinter.print_object_budget_lower
#print axioms SectorLisp.AssemblyPrinter.print_list_budget_lower
#print axioms SectorLisp.AssemblyPrinter.print_object_has_budget
#print axioms SectorLisp.AssemblyPrinter.print_list_has_budget
#print axioms SectorLisp.AssemblyPrinter.print_list_budget_same_dx
