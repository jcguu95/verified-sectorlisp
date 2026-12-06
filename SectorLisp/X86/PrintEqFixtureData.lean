import SectorLisp.X86.AssemblyRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- Fully specified procedure fixture RAM. The pinned 512-byte image is
loaded at 7C00h. INT10 points to 0000:0400 containing IRET; one upper-heap
cell holds (EQ . NIL); the actual caller stack word is 468. No output value,
execution trace or BIOS result is encoded into these definitions. -/
def printEqFixtureMemory (point : Address) : Byte :=
  if point.toNat=65 then 4
  else if point.toNat=1024 then 207
  else if point.toNat=64512 then 47
  else if point.toNat=33792 then 212
  else if point.toNat=33793 then 1
  else if 31744 ≤ point.toNat ∧ point.toNat < 32256 then
    BitVec.ofNat 8 (binaryByte (point.toNat-31744))
  else 0

def printEqFixtureHeap (address : Nat) : Option Cell :=
  if address=0 then some (.atom 47,.atom 0) else none

def printEqFixtureWorld : BiosWorld := ⟨[],[]⟩

def printEqFixtureSemantic : AssemblyLisp.EvalState :=
  ⟨⟨printEqFixtureHeap,1⟩,nilAtomicFields,0,printEqFixtureWorld⟩

def printEqFixtureState : State where
  regs := fun reg => match reg with
    | .ax => 28
    | .cx => 32772
    | .bx => 2
    | .sp => 2048
    | .si => 32768
    | _ => 0
  segments := fun _ => 0x7c0
  ip := 334
  flags := ⟨false,false,false,false,false,false,false,false,false⟩
  memory := printEqFixtureMemory

private theorem image_byte_bound (offset : Nat) (bound : offset < 512) : binaryByte offset < 256 :=
  (show ∀ index : Fin 512, binaryByte index.val < 256 from by decide) ⟨offset,bound⟩

/-- Actual initialized RAM loads every byte of the pinned full image. -/
theorem print_eq_fixture_image : CodeLoaded printEqFixtureState := by
  intro offset bound
  have point : (physical (0x7c0 : Word) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  change (printEqFixtureMemory (physical (0x7c0 : Word) (BitVec.ofNat 16 offset))).toNat=binaryByte offset
  unfold printEqFixtureMemory
  rw [point]
  have range : 31744 ≤ 31744+offset ∧ 31744+offset < 32256 := by omega
  have n65 : 31744+offset ≠ 65 := by omega
  have n1024 : 31744+offset ≠ 1024 := by omega
  have n64512 : 31744+offset ≠ 64512 := by omega
  have n33792 : 31744+offset ≠ 33792 := by omega
  have n33793 : 31744+offset ≠ 33793 := by omega
  simp only [if_neg n65,if_neg n1024,if_neg n64512,if_neg n33792,if_neg n33793,if_pos range]
  have offsetBack : 31744+offset-31744=offset := by omega
  rw [offsetBack]
  exact Nat.mod_eq_of_lt (image_byte_bound offset bound)

private theorem heap_entry {address : Nat} {car cdr : Ptr}
    (found : printEqFixtureHeap address=some (car,cdr)) :
    address=0 ∧ car=.atom 47 ∧ cdr=.atom 0 := by
  by_cases zero : address=0
  · subst address
    have pair : (Ptr.atom 47,Ptr.atom 0)=(car,cdr) := Option.some.inj found
    exact ⟨rfl,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · simp [printEqFixtureHeap,zero] at found

/-- One genuine allocated argument cell and the exact binary NIL fields
establish the complete heap/atomic/cache representation for this caller. -/
theorem print_eq_fixture_memory_rep : EvalMemoryRep printEqFixtureSemantic printEqFixtureState := by
  have heap : MachineHeap printEqFixtureState printEqFixtureHeap 1 := by
    refine ⟨rfl,by decide,rfl,?_,?_,?_⟩
    · intro address car cdr found
      rw [(heap_entry found).1]
      decide
    · intro address car cdr found
      have entry := heap_entry found
      rw [entry.2.1,entry.2.2]
      constructor
      · change 47 < 32768
        decide
      · change 0 < 32768
        decide
    · intro address car cdr found
      have entry := heap_entry found
      rw [entry.1,entry.2.1,entry.2.2]
      unfold MachineCell
      decide
  exact ⟨heap,runtime_nil_atomic_fields (runtimeCode_of_image print_eq_fixture_image) rfl rfl 1,rfl⟩

theorem print_eq_fixture_atomic_floor :
    ∀ symbol car cdr, printEqFixtureSemantic.atomicFields symbol=some (car,cdr) →
      symbol+3 < (printEqFixtureState.regs .sp).toNat-8 := by
  intro symbol car cdr found
  change nilAtomicFields symbol=some (car,cdr) at found
  by_cases zero : symbol=0
  · subst symbol
    decide
  · simp [nilAtomicFields,zero] at found

theorem print_eq_fixture_vector_data :
    read16 printEqFixtureState.memory (64 : Address)=(1024 : Word) ∧
    read16 printEqFixtureState.memory (66 : Address)=(0 : Word) ∧
    printEqFixtureState.memory (1024 : Address)=BitVec.ofNat 8 207 :=
  ⟨by decide,by decide,by decide⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_eq_fixture_image
#print axioms SectorLisp.X86.print_eq_fixture_memory_rep
#print axioms SectorLisp.X86.print_eq_fixture_atomic_floor
#print axioms SectorLisp.X86.print_eq_fixture_vector_data
