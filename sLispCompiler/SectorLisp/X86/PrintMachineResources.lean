import SectorLisp.X86.PrintListHeadPrelude
import SectorLisp.X86.PrintPutCharacter
import SectorLisp.X86.PrintReturnPost
import SectorLisp.AssemblyPrintBudget

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Independent concrete resources for finite PRINT. The stack reserve is
supplied by pure semantic annotation; names include their terminating NUL.
No successful machine execution or child endpoint occurs in this predicate. -/
structure PrintMachineResources (printContext : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (reserve : Nat) (before : State) : Prop where
  code : RuntimeCodeLoaded before
  heap : MachineHeap before semantic.data.heap semantic.data.next
  cs : before.segments .cs=0x7c0
  ss : before.segments .ss=0x7c0
  direction : before.flags.direction=false
  bx : before.regs .bx=2
  context : PrintContextRep printContext before
  lower : 512+reserve≤(before.regs .sp).toNat
  upper : (before.regs .sp).toNat+1<32768
  symbols : ∀ (offset : Nat) (name : List Byte), names offset=some name →
    SymbolName before offset name ∧ offset+name.length<(before.regs .sp).toNat-reserve

theorem print_resources_weaken {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {large small : Nat} {before : State}
    (resources : PrintMachineResources context semantic names large before) (budget : small≤large) :
    PrintMachineResources context semantic names small before := by
  refine ⟨resources.code,resources.heap,resources.cs,resources.ss,resources.direction,
    resources.bx,resources.context,?_,resources.upper,?_⟩
  · have lower := resources.lower
    omega
  · intro offset name lookup
    have represented := resources.symbols offset name lookup
    exact ⟨represented.1,by have extent := represented.2; omega⟩

private theorem head_prefix_stack {before : State} (lower : 524≤(before.regs .sp).toNat) :
    ((printListHeadCall before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
  have first : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have second : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [first]; omega)
  rw [(print_list_head_registers before).1,second,first]
  omega

/-- The actual prelude and character prefix together exclude twelve bytes:
four list-save bytes and the eight-byte character CALL/INT area. -/
theorem print_head_prefix_bytes {context : PrintContext} {before middle : State}
    {world between : BiosWorld} (entry : before.ip=124) (ss : before.segments .ss=0x7c0)
    (lower : 524≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between)
    {point : Address} (protection : PrintBootProtected 12 before point) :
    middle.memory point=before.memory point := by
  have stack := head_prefix_stack lower
  have characterProtected : PrintNameBootProtected (printListHeadCall before) point := by
    unfold PrintNameBootProtected
    rw [stack]
    rcases protection with ⟨boot,bound,outside⟩
    refine ⟨boot,bound,?_⟩
    rcases outside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have preludeOutside : point.toNat<31744+((before.regs .sp).toNat-4) ∨
      31744+(before.regs .sp).toNat≤point.toNat := by
    rcases protection.2.2 with left | right
    · exact Or.inl (by omega)
    · exact Or.inr right
  exact (separator.bytes point characterProtected).trans
    (print_list_head_byte_frame entry ss (by omega) upper preludeOutside)

/-- Actual prefix stores and firmware leave the original names readable
below the twelve-byte save interval, including each terminating NUL. -/
theorem print_head_prefix_name {context : PrintContext} {before middle : State}
    {world between : BiosWorld} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (entry : before.ip=124)
    (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 524≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between)
    (separate : offset+name.length<(before.regs .sp).toNat-12) : SymbolName middle offset name := by
  apply symbolName_frame represented
  intro i inside
  rw [separator.segments,(print_list_head_registers before).2.2.2.1]
  have bound := represented.bound
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact print_head_prefix_bytes entry ss lower upper separator
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩

/-- A parent annotation with headReserve+4 available derives every concrete
resource at the actual CAR170 state. Names, heap, controls, BX and stack bounds
are transported from the actual prelude/prefix; no child-resource premise or
child execution is supplied. -/
theorem print_head_resources {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {parentReserve headReserve address : Nat} {car cdr : Ptr}
    {before middle : State} {world between : BiosWorld}
    (resources : PrintMachineResources context semantic names parentReserve before)
    (cell : semantic.data.heap address=some (car,cdr)) (entry : before.ip=124)
    (source : before.regs .si=encodeCell address) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between) :
    PrintMachineResources context semantic names headReserve middle ∧
    middle.regs .si=encodePtr car ∧
    printRegistersOf middle=putCharacter (printRegistersOf before) (readByteReg before .al) ∧
    PtrInHeap semantic.data.next car := by
  have lower : 524≤(before.regs .sp).toNat := by
    have initial := resources.lower
    omega
  have prelude := print_list_head_prelude_execution resources.heap cell resources.code entry
    resources.cs resources.ss (by omega) resources.upper source resources.bx world
  have registers := print_list_head_registers before
  have stack : (middle.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [separator.stack]
    exact head_prefix_stack lower
  have callUpper : ((printListHeadCall before).regs .sp).toNat+1<32768 := by
    rw [head_prefix_stack lower]
    have upper := resources.upper
    omega
  have middleHeap := print_put_character_heap prelude.2.2.2.1 separator callUpper
  have middleResources : PrintMachineResources context semantic names headReserve middle := by
    refine ⟨separator.code,middleHeap,
      (congrFun separator.segments .cs).trans resources.cs,
      (congrFun separator.segments .ss).trans resources.ss,
      separator.direction.trans resources.direction,
      (separator.registers .bx (by decide) (by decide) (by decide)).trans
        ((registers.2.2.1 .bx (by decide) (by decide)).trans resources.bx),separator.context,?_,?_,?_⟩
    · rw [stack]
      have initial := resources.lower
      omega
    · rw [stack]
      have upper := resources.upper
      omega
    · intro offset name lookup
      have original := resources.symbols offset name lookup
      have extent : offset+name.length<(before.regs .sp).toNat-12 := by
        have old := original.2
        omega
      refine ⟨print_head_prefix_name original.1 entry resources.heap.ds resources.ss lower resources.upper separator extent,?_⟩
      rw [stack]
      have old := original.2
      omega
  have sameAl : readByteReg (printListHeadCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printListHeadCall before).regs .ax).toNat/1)=
      BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [registers.2.2.1 .ax (by decide) (by decide)]
  have pair : printRegistersOf middle=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    rw [separator.pair,sameAl]
    unfold putCharacter printRegistersOf
    rw [registers.2.2.1 .dx (by decide) (by decide)]
  exact ⟨middleResources,(separator.registers .si (by decide) (by decide) (by decide)).trans
    prelude.2.2.2.2.2.1,pair,(resources.heap.children address car cdr cell).1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_resources_weaken
#print axioms SectorLisp.X86.print_head_prefix_bytes
#print axioms SectorLisp.X86.print_head_prefix_name
#print axioms SectorLisp.X86.print_head_resources
