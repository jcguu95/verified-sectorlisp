import SectorLispWasm.InternRepresentation
import SectorLispWasm.EvalMemory
import SectorLispWasm.ReadInternMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Independent source bytes after one complete name creation, including its NUL.
The view updates every address, including words crossing the spelling boundary. -/
def internCreatedView (old : Nat → X86.Byte) (offset : Nat)
    (bytes : List X86.Byte) (address : Nat) : X86.Byte :=
  if offset ≤ address ∧ address < offset + bytes.length then
    bytes[address-offset]?.getD 0
  else if address = offset + bytes.length then 0 else old address

/-- The exact native byte-copy/NUL memory agrees at every address with the
independent source update. No machine outcome or post-state representation is assumed. -/
theorem intern_created_view (m : Memory) (old : Nat → X86.Byte)
    (stored : ∀ a, memoryView m.data a = old a) (offset : Nat)
    (bytes : List X86.Byte) (room : offset+bytes.length+1 ≤ lengthMem m) :
    ∀ a, memoryView (internCreatedMemory m offset bytes).data a =
      internCreatedView old offset bytes a := by
  intro a
  by_cases inside : offset ≤ a ∧ a < offset+bytes.length
  · have index : a-offset < bytes.length := by omega
    have found : bytes[a-offset]? = some bytes[a-offset] :=
      List.getElem?_eq_getElem index
    have actual := (intern_created_name m offset bytes room).bytes
      (a-offset) bytes[a-offset] found
    have address : offset+(a-offset)=a := by omega
    rw [address] at actual
    simpa [internCreatedView,inside,found] using actual
  · by_cases nul : a=offset+bytes.length
    · subst a
      simpa only [internCreatedView,inside,ite_false,ite_true] using
        (intern_created_name m offset bytes room).nul
    · rw [internCreatedMemory_outside m offset bytes room a (by omega),stored]
      simp only [internCreatedView,inside,ite_false,nul]

def sourceHalf (view : Nat → X86.Byte) (address : Nat) : I32 :=
  halfWord (view address) (view (address+1))

/-- All atom-region words whose two unsigned fields are atoms. This uses the
current byte view rather than a frozen table of initially named symbols.
Cell-valued and invalid raw fields remain separate obligations. -/
def viewAtomicFields (view : Nat → X86.Byte) (symbol : Nat) : Option Cell :=
  if symbol+3<32768 ∧ (sourceHalf view symbol).toNat<32768 ∧
      (sourceHalf view (symbol+2)).toNat<32768 then
    some (.atom (sourceHalf view symbol).toNat,
      .atom (sourceHalf view (symbol+2)).toNat)
  else none

theorem view_atomic_fields_iff (view : Nat → X86.Byte) (symbol : Nat) (p q : Ptr) :
    viewAtomicFields view symbol=some (p,q) ↔
      symbol+3<32768 ∧ (sourceHalf view symbol).toNat<32768 ∧
      (sourceHalf view (symbol+2)).toNat<32768 ∧
      p=.atom (sourceHalf view symbol).toNat ∧
      q=.atom (sourceHalf view (symbol+2)).toNat := by
  unfold viewAtomicFields
  by_cases h : symbol+3<32768 ∧ (sourceHalf view symbol).toNat<32768 ∧
      (sourceHalf view (symbol+2)).toNat<32768
  · simp [h.1,h.2.1,h.2.2,eq_comm]
  · constructor
    · intro found
      simp only [h,ite_false] at found
      cases found
    · intro fields
      exact False.elim (h ⟨fields.1,fields.2.1,fields.2.2.1⟩)

/-- The independent byte view supplies both actual physical halfword loads for
every defined atom pair, including newly interned names. -/
theorem view_atomic_fields_stored (m : Memory) (view : Nat → X86.Byte)
    (stored : ∀ a, memoryView m.data a=view a) (symbol : Nat) (p q : Ptr)
    (found : viewAtomicFields view symbol=some (p,q)) :
    symbol+3<32768 ∧ Encodable p ∧ Encodable q ∧
      halfAt m symbol=runtimeWord p ∧ halfAt m (symbol+2)=runtimeWord q := by
  obtain ⟨room,head,tail,rfl,rfl⟩ := (view_atomic_fields_iff view symbol p q).mp found
  refine ⟨room,head,tail,?_,?_⟩
  · simp only [halfAt,stored,sourceHalf,runtimeWord,SlispCompiler.pointerWord,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · simp only [halfAt,stored,sourceHalf,runtimeWord,SlispCompiler.pointerWord,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- The actual completed intern creation establishes the updated fields by
the byte-copy proof, without assuming a successful field call. -/
theorem intern_created_atomic_fields (m : Memory) (view : Nat → X86.Byte)
    (stored : ∀ a, memoryView m.data a=view a) (offset : Nat)
    (bytes : List X86.Byte) (room : offset+bytes.length+1≤lengthMem m)
    (symbol : Nat) (p q : Ptr)
    (found : viewAtomicFields (internCreatedView view offset bytes) symbol=some (p,q)) :
    symbol+3<32768 ∧ Encodable p ∧ Encodable q ∧
      halfAt (internCreatedMemory m offset bytes) symbol=runtimeWord p ∧
      halfAt (internCreatedMemory m offset bytes) (symbol+2)=runtimeWord q :=
  view_atomic_fields_stored _ _ (intern_created_view m view stored offset bytes room)
    symbol p q found

/-- Refreshing the source field view after the actual intern writes restores
the existing full EvalMemory representation and preserves its allocated heap.
This is a representation step; threading it through READ remains separate. -/
theorem EvalMemory.afterInternView {st : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory st m) (view : Nat → X86.Byte)
    (stored : ∀ a, memoryView m.data a=view a) (offset : Nat)
    (bytes : List X86.Byte) (room : offset+bytes.length+1≤lengthMem m)
    (atom : offset+bytes.length+1≤32768) :
    EvalMemory {st with atomicFields:=viewAtomicFields (internCreatedView view offset bytes)}
      (internCreatedMemory m offset bytes) := by
  have length := internCreatedMemory_length m offset bytes room
  refine ⟨⟨intern_created_heap memory.stored offset bytes room atom,
    memory.domain,memory.width,memory.address,?_,memory.children⟩,?_,?_⟩
  · intro index bound
    rw [length]
    exact memory.capacity index bound
  · rw [length]
    exact memory.atomMemory
  · intro symbol p q found
    exact intern_created_atomic_fields m view stored offset bytes room symbol p q found

/-- The independent source view follows the same original name lookup: a hit
retains memory; a new name writes the complete spelling and terminating NUL. -/
def internResultView (view : Nat → X86.Byte) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat) : Nat → X86.Byte :=
  match X86.firstInitialName token records with
  | some _ => view
  | none => internCreatedView view finish token

theorem intern_result_view (m : Memory) (view : Nat → X86.Byte)
    (stored : ∀ a, memoryView m.data a=view a) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat)
    (room : X86.firstInitialName token records=none → finish+token.length+1≤lengthMem m) :
    ∀ a, memoryView (internResultMemory m token records finish).data a=
      internResultView view token records finish a := by
  cases lookup : X86.firstInitialName token records with
  | some symbol => simpa only [internResultMemory,internResultView,lookup] using stored
  | none =>
    simpa only [internResultMemory,internResultView,lookup] using
      intern_created_view m view stored finish token (room lookup)

/-- Both actual intern outcomes preserve the allocated source heap and provide
the refreshed atom view, with capacity required only for a newly created name. -/
theorem EvalMemory.afterInternResultView {st : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory st m) (view : Nat → X86.Byte)
    (stored : ∀ a, memoryView m.data a=view a) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat)
    (room : X86.firstInitialName token records=none → finish+token.length+1≤lengthMem m)
    (atom : X86.firstInitialName token records=none → finish+token.length+1≤32768) :
    EvalMemory {st with atomicFields:=viewAtomicFields (internResultView view token records finish)}
      (internResultMemory m token records finish) := by
  cases lookup : X86.firstInitialName token records with
  | some symbol =>
    simp only [internResultMemory,internResultView,lookup]
    refine ⟨memory.toAssocMemory,memory.atomMemory,?_⟩
    intro symbol p q found
    exact view_atomic_fields_stored m view stored symbol p q found
  | none =>
    simpa only [internResultMemory,internResultView,lookup] using
      memory.afterInternView view stored finish token (room lookup) (atom lookup)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_created_view
#print axioms SectorLisp.WasmBridge.view_atomic_fields_iff
#print axioms SectorLisp.WasmBridge.view_atomic_fields_stored
#print axioms SectorLisp.WasmBridge.intern_created_atomic_fields
#print axioms SectorLisp.WasmBridge.EvalMemory.afterInternView
#print axioms SectorLisp.WasmBridge.intern_result_view
#print axioms SectorLisp.WasmBridge.EvalMemory.afterInternResultView
