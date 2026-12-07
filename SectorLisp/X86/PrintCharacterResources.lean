import SectorLisp.X86.PrintMachineResources

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The real character CALL/INT/RET preserves the full object-print budget.
Every symbol's terminating NUL is framed below its eight-byte save area. -/
theorem print_character_resources {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {reserve : Nat} {before out : State} {world after : BiosWorld}
    (resources : PrintMachineResources context semantic names reserve before)
    (minimum : 8≤reserve) (post : PrintPutCharacterPost context before out world after) :
    PrintMachineResources context semantic names reserve out := by
  refine ⟨post.code,print_put_character_heap resources.heap post resources.upper,
    (congrFun post.segments .cs).trans resources.cs,
    (congrFun post.segments .ss).trans resources.ss,post.direction.trans resources.direction,
    (post.registers .bx (by decide) (by decide) (by decide)).trans resources.bx,post.context,?_,?_,?_⟩
  · rw [post.stack]
    exact resources.lower
  · rw [post.stack]
    exact resources.upper
  · intro offset name lookup
    have original := resources.symbols offset name lookup
    refine ⟨?_,?_⟩
    · apply symbolName_frame original.1
      intro i inside
      rw [post.segments]
      have extent := original.2
      have bound := original.1.bound
      have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=
          31744+offset+i := by
        rw [resources.heap.ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,
        Or.inl (by rw [point]; omega)⟩
    · rw [post.stack]
      exact original.2

end SectorLisp.X86

#print axioms SectorLisp.X86.print_character_resources
