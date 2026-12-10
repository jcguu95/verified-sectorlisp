import SectorLisp.AssemblyEval
import SectorLisp.X86.HeapRep
import SectorLisp.X86.PrintHeader

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Every defined atomic field pair is tied to real DS word reads and bounded
typed pointers. Undefined atomic fields do not assert facts about RAM. The
read extent stays in the atom address range, below the four-byte cons heap. -/
def AtomicFieldsRep (view : Nat → Option Cell) (st : State) (next : Nat) : Prop :=
  ∀ symbol car cdr, view symbol = some (car,cdr) →
    symbol+3 < 32768 ∧ (PtrInHeap next car ∧ PtrInHeap next cdr) ∧
      MachineCell st (encodePtr (.atom symbol)) (encodePtr car) (encodePtr cdr)

/-- Memory/cache part of the assembly evaluator representation. The BIOS
world is external to CPU RAM and must be related to the chosen environment
trace separately. Register arguments/return positions are procedure contracts. -/
structure EvalMemoryRep (semantic : AssemblyLisp.EvalState) (machine : State) : Prop where
  heap : MachineHeap machine semantic.data.heap semantic.data.next
  atomic : AtomicFieldsRep semantic.atomicFields machine semantic.data.next
  cache : machine.regs .bp = semantic.cache

/-- The same heap-aware fetch covers cons memory and defined atomic fields.
It returns actual encoded machine words while retaining child-pointer bounds;
unfolded tree equality is not substituted for encoded pointer identity. -/
theorem assembly_fetch_words {semantic : AssemblyLisp.EvalState} {machine : State}
    (rep : EvalMemoryRep semantic machine) {pointer car cdr : Ptr}
    (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr)) :
    (PtrInHeap semantic.data.next car ∧ PtrInHeap semantic.data.next cdr) ∧
      MachineCell machine (encodePtr pointer) (encodePtr car) (encodePtr cdr) := by
  cases pointer with
  | atom symbol =>
    have fields := rep.atomic symbol car cdr cell
    exact ⟨fields.2.1,fields.2.2⟩
  | cell address =>
    exact ⟨rep.heap.children address car cdr cell,rep.heap.encoded address car cdr cell⟩

/-- The second NIL field is the actual bytes 'L', NUL, not the next symbol T.
This is a word-reading fact under the fixed loaded code and boot DS. -/
theorem runtime_nil_cdr_word {st : State} (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) :
    loadWord st .ds (BitVec.ofNat 16 2) = BitVec.ofNat 16 76 := by
  have low : (st.memory (physical 0x7c0 (BitVec.ofNat 16 2))).toNat = 76 := by
    have byte := loaded 2 (by decide)
    rw [cs,show binaryByte 2=76 from by decide] at byte
    exact byte
  have high : (st.memory (physical 0x7c0 (BitVec.ofNat 16 3))).toNat = 0 := by
    have byte := loaded 3 (by decide)
    rw [cs,show binaryByte 3=0 from by decide] at byte
    exact byte
  have next : physical 0x7c0 (BitVec.ofNat 16 2)+1 =
      physical 0x7c0 (BitVec.ofNat 16 3) := by decide
  unfold loadWord read16
  rw [ds,next,low,high]

def nilAtomicFields (symbol : Nat) : Option Cell :=
  if symbol=0 then some (.atom 18766,.atom 76) else none

/-- A concrete initial atomic view is represented for every heap frontier.
It enables typed CAR/CDR of NIL to reflect the assembly's actual header reads,
without claiming a complete PRINT trace or inventing fields at address 18766. -/
theorem runtime_nil_atomic_fields {st : State} (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) (next : Nat) :
    AtomicFieldsRep nilAtomicFields st next := by
  intro symbol car cdr fields
  by_cases nil : symbol=0
  · subst symbol
    have exactFields : (Ptr.atom 18766,Ptr.atom 76) = (car,cdr) :=
      Option.some.inj (by simpa [nilAtomicFields] using fields)
    rcases Prod.mk.inj exactFields with ⟨rfl,rfl⟩
    refine ⟨by decide,⟨show 18766 < 32768 from by decide,
      show 76 < 32768 from by decide⟩,?_⟩
    change loadWord st .ds (BitVec.ofNat 16 0) = BitVec.ofNat 16 18766 ∧
      loadWord st .ds (BitVec.ofNat 16 0+2) = BitVec.ofNat 16 76
    rw [show BitVec.ofNat 16 0+2=BitVec.ofNat 16 2 from by decide]
    exact ⟨runtime_nil_car_word loaded cs ds,runtime_nil_cdr_word loaded cs ds⟩
  · simp [nilAtomicFields,nil] at fields

/-- The exact field result can be translated back to the semantic primitive.
This is a primitive operation theorem under representation, not yet a decoded
CAR/RET instruction trace. -/
theorem assembly_car_nil {semantic : AssemblyLisp.EvalState} {machine : State}
    (rep : EvalMemoryRep semantic machine)
    (nilView : semantic.atomicFields 0 = some (.atom 18766,.atom 76)) :
    loadWord machine .ds (encodePtr (.atom 0)) = encodePtr (.atom 18766) :=
  (rep.atomic 0 (.atom 18766) (.atom 76) nilView).2.2.1

/-- The actual 8086 representation preserves EQ's encoded identity. Capacity
and pointer bounds exclude truncation/aliasing in the 16-bit encoding; the
old C Int encoding is not used as a surrogate machine word. -/
theorem assembly_eq_machine_word {next : Nat} (capacity : next < 8192)
    {p q : Ptr} (pBound : PtrInHeap next p) (qBound : PtrInHeap next q) :
    encodePtr (AssemblyLisp.eqResult p q) =
      if encodePtr p = encodePtr q then BitVec.ofNat 16 4 else BitVec.ofNat 16 0 := by
  by_cases same : p=q
  · subst q
    simp [AssemblyLisp.eqResult,AssemblyLisp.truth,encodePtr]
  · have different : encodePtr p ≠ encodePtr q := by
      intro words
      exact same (encodePtr_injective capacity pBound qBound words)
    simp only [AssemblyLisp.eqResult,if_neg same,if_neg different]
    rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.assembly_fetch_words
#print axioms SectorLisp.X86.runtime_nil_cdr_word
#print axioms SectorLisp.X86.runtime_nil_atomic_fields
#print axioms SectorLisp.X86.assembly_car_nil
#print axioms SectorLisp.X86.assembly_eq_machine_word
