import SectorLisp.AsmBinding

namespace SectorLisp.WasmBridge

/-- Source-only lookup budget, counting one native tick per visited binding.
No machine execution, represented-memory assertion or successful callee is a premise. -/
inductive AssocCost (heap : Heap) (key : Ptr) : Ptr → Ptr → Nat → Prop where
  | hit {environment binding tail value} :
      Lisp.fetch heap environment=some (binding,tail) →
      Lisp.fetch heap binding=some (key,value) → AssocCost heap key environment value 1
  | miss {environment binding tail other value result cost} :
      Lisp.fetch heap environment=some (binding,tail) →
      Lisp.fetch heap binding=some (other,value) → key≠other →
      AssocCost heap key tail result cost → AssocCost heap key environment result (1+cost)

/-- Pairlis visits each parameter once, allocating a binding then an environment cell.
Its NIL entry costs one tick; a nonempty entry plus its two allocations costs three. -/
inductive PairlisCost : Lisp.State → Ptr → Ptr → Ptr → Lisp.State → Ptr → Nat → Prop where
  | nil (st arguments environment) : PairlisCost st (.atom 0) arguments environment st environment 1
  | binding {st out parameters arguments environment p ps q qs result cost} :
      Lisp.fetch st.heap parameters=some (p,ps) →
      Lisp.fetch st.heap arguments=some (q,qs) →
      PairlisCost (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment)
        ps qs (.cell (st.next+1)) out result cost →
      PairlisCost st parameters arguments environment out result (3+cost)

theorem assoc_cost_exists {heap : Heap} {key environment result : Ptr}
    (source : AssemblyLisp.Assoc heap key environment result) :
    ∃ cost, AssocCost heap key environment result cost := by
  induction source with
  | hit envCell bindingCell => exact ⟨1,.hit envCell bindingCell⟩
  | miss envCell bindingCell different child ih =>
    obtain ⟨cost,budget⟩:=ih
    exact ⟨1+cost,.miss envCell bindingCell different budget⟩

theorem assoc_cost_erases {heap : Heap} {key environment result : Ptr} {cost : Nat}
    (source : AssocCost heap key environment result cost) :
    AssemblyLisp.Assoc heap key environment result := by
  induction source with
  | hit envCell bindingCell => exact .hit envCell bindingCell
  | miss envCell bindingCell different child ih => exact .miss envCell bindingCell different ih

theorem assoc_cost_positive {heap : Heap} {key environment result : Ptr} {cost : Nat}
    (source : AssocCost heap key environment result cost) : 0<cost := by
  cases source <;> omega

theorem pairlis_cost_exists {st out : Lisp.State} {parameters arguments environment result : Ptr}
    (source : AssemblyLisp.Pairlis st parameters arguments environment out result) :
    ∃ cost, PairlisCost st parameters arguments environment out result cost := by
  induction source with
  | nil st arguments environment => exact ⟨1,.nil st arguments environment⟩
  | binding hp hq child ih =>
    obtain ⟨cost,budget⟩:=ih
    exact ⟨3+cost,.binding hp hq budget⟩

theorem pairlis_cost_erases {st out : Lisp.State} {parameters arguments environment result : Ptr} {cost : Nat}
    (source : PairlisCost st parameters arguments environment out result cost) :
    AssemblyLisp.Pairlis st parameters arguments environment out result := by
  induction source with
  | nil st arguments environment => exact .nil st arguments environment
  | binding hp hq child ih => exact .binding hp hq ih

/-- The budget fixes the exact source allocation count, rather than assuming a heap frame. -/
theorem pairlis_cost_allocation_count {st out : Lisp.State} {parameters arguments environment result : Ptr}
    {cost : Nat} (source : PairlisCost st parameters arguments environment out result cost) :
    ∃ bindings, cost=1+3*bindings ∧ out.next=st.next+2*bindings := by
  induction source with
  | nil st arguments environment => exact ⟨0,by omega,by omega⟩
  | @binding st out parameters arguments environment p ps q qs result cost hp hq child ih =>
    obtain ⟨bindings,budget,allocated⟩:=ih
    have count : out.next=st.next+2+2*bindings := by simpa only [Lisp.alloc] using allocated
    exact ⟨bindings+1,by omega,by omega⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.assoc_cost_exists
#print axioms SectorLisp.WasmBridge.assoc_cost_erases
#print axioms SectorLisp.WasmBridge.assoc_cost_positive
#print axioms SectorLisp.WasmBridge.pairlis_cost_exists
#print axioms SectorLisp.WasmBridge.pairlis_cost_erases
#print axioms SectorLisp.WasmBridge.pairlis_cost_allocation_count
