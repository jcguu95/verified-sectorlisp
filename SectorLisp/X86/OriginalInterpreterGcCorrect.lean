import SectorLisp.X86.OriginalInterpreterEvalCorrect
import SectorLisp.X86.GcCollectionBudget

namespace SectorLisp.X86.OriginalInterpreter

/-- Inputs to the existing fixed-image car-first collector. -/
structure GcCollection where
  heap : Heap -- Original source heap.
  mark : Nat -- Cells below this boundary are retained in place.
  frontier : Nat -- Original heap allocation frontier.
  root : Ptr -- Root to collect.
  value : Value -- Lisp value represented by the original root.

/-- Exact source-data premises of the existing collection theorem. -/
structure ValidCollectionData (collection : GcCollection) : Prop where
  ordered : HeapOrdered collection.heap -- The source heap has the existing ordered allocation structure.
  represents : Represents collection.heap collection.root collection.value -- The root represents the specified Lisp value.
  order : collection.mark ≤ collection.frontier -- The retained prefix ends within the original frontier.
  rootBound : PtrInHeap collection.frontier collection.root -- The root satisfies the original pointer bound.

/-- Exact RAM, code, registers and caller arguments at the original GC entry. -/
structure MachineStartsAtGC (machine : MachineState) (collection : GcCollection) : Prop where
  heap : MachineHeap machine collection.heap collection.frontier -- Actual RAM represents the original heap and frontier.
  loaded : RuntimeCodeLoaded machine -- The original runtime instructions are loaded.
  entry : machine.ip = 448 -- Start at the original POP DX collection continuation.
  cs : machine.segments .cs = 0x7c0 -- Code segment required by the fixed binary.
  ss : machine.segments .ss = 0x7c0 -- Stack segment required by the fixed binary.
  es : machine.segments .es = 0x7c0 -- Destination segment required by the relocation loop.
  bx : machine.regs .bx = 2 -- Original field/word-size calling convention.
  forward : machine.flags.direction = false -- The relocation loop copies forward.
  root : machine.regs .ax = encodePtr collection.root -- AX contains the original root word.
  savedMark : loadWord machine .ss (machine.regs .sp) = encodeCell collection.mark -- The caller saved the collection boundary on the stack.

/-- Exact stack and heap capacity premises, without a machine-success premise. -/
structure CollectionFitsResources (machine : MachineState) (collection : GcCollection) : Prop where
  stack : 512 + 4 * (collection.value.depth + 1) ≤ (machine.regs .sp).toNat -- Enough stack for recursive copying above the code area.
  stackUpper : (machine.regs .sp).toNat + 5 < 32768 -- The saved caller words remain below the heap area.
  capacity : collection.frontier + collection.value.cells < 8192 -- Enough original 16-bit heap space for the copied tree.

structure GcExecution where
  copied : CopyResult -- Logical copier result before relocation.
  final : State -- Final 8086 registers and RAM.
  steps : Nat -- Number of executed instructions.

def collectedHeap (collection : GcCollection) (execution : GcExecution) : Heap :=
  C.compactHeap execution.copied.heap collection.mark collection.frontier
    (execution.copied.next - collection.frontier) -- Exact original relocation of the scratch suffix.

def collectedFrontier (collection : GcCollection) (execution : GcExecution) : Nat :=
  collection.mark + (execution.copied.next - collection.frontier) -- Frontier after compaction.

def collectedRoot (collection : GcCollection) (execution : GcExecution) : Ptr :=
  mapPtr (C.renumber collection.mark collection.frontier) execution.copied.root -- Root after the same pointer renumbering.

def ExecutesGC (machine : MachineState) (execution : GcExecution) : Prop :=
  Steps execution.steps machine execution.final -- The original finite instruction-execution relation.

def ReturnsExpectedCollection (collection : GcCollection) (execution : GcExecution) : Prop :=
  copy collection.heap collection.mark (collection.value.depth + 1)
    collection.heap collection.frontier collection.root = some execution.copied ∧ -- The original copier actually produces this result.
  C.HeapCollect collection.mark collection.heap collection.frontier collection.root
    (collectedHeap collection execution) (collectedFrontier collection execution) (collectedRoot collection execution) ∧ -- The result satisfies the original collection relation.
  MachineHeap execution.final (collectedHeap collection execution) (collectedFrontier collection execution) ∧ -- Final RAM represents the relocated heap.
  execution.final.regs .ax = encodePtr (collectedRoot collection execution) ∧ -- AX returns the relocated root.
  PtrInHeap (collectedFrontier collection execution) (collectedRoot collection execution) -- The returned root satisfies the final pointer bound.

def PreservesLispValue (collection : GcCollection) (execution : GcExecution) : Prop :=
  Represents (collectedHeap collection execution) (collectedRoot collection execution) collection.value -- The relocated root represents the same Lisp value.

def PreservesOldCells (collection : GcCollection) (execution : GcExecution) : Prop :=
  OldAgree collection.heap (collectedHeap collection execution) collection.mark -- Every source cell below the saved boundary is unchanged.

def ReturnsToCaller (machine : MachineState) (execution : GcExecution) : Prop :=
  execution.final.ip = loadWord machine .ss (machine.regs .sp + BitVec.ofNat 16 4) ∧ -- Return to the original caller address.
  execution.final.regs .dx = loadWord machine .ss (machine.regs .sp + BitVec.ofNat 16 2) ∧ -- Restore the saved environment word.
  execution.final.regs .sp = machine.regs .sp + 6 -- Consume the boundary, environment and return words.

def PreservesMachineFrame (machine : MachineState) (collection : GcCollection) (execution : GcExecution) : Prop :=
  (∀ address, CollectionOutside machine collection.mark execution.copied.next (collection.value.depth + 1) address →
    execution.final.memory address = machine.memory address) ∧ -- Preserve every byte outside the original GC footprint.
  execution.final.segments = machine.segments ∧ -- Preserve all segment registers.
  execution.final.flags.direction = machine.flags.direction ∧ -- Preserve the direction flag.
  (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
    execution.final.regs reg = machine.regs reg) -- Preserve every register outside the original clobber set.

def HasExactInstructionCount (collection : GcCollection) (execution : GcExecution) : Prop :=
  execution.steps = 16 + 23 * (execution.copied.next - collection.frontier) -- Exact instruction count from the existing theorem.

/-- The complete original conclusion, before readable regrouping. -/
def OriginalGcContract (collection : GcCollection) (machine : MachineState) : Prop :=
  ∃ (r : CopyResult) (out : State) (steps : Nat),
    copy collection.heap collection.mark (collection.value.depth+1) collection.heap collection.frontier collection.root = some r ∧
    Steps steps machine out ∧
    C.HeapCollect collection.mark collection.heap collection.frontier collection.root
      (C.compactHeap r.heap collection.mark collection.frontier (r.next-collection.frontier))
      (collection.mark+(r.next-collection.frontier)) (mapPtr (C.renumber collection.mark collection.frontier) r.root) ∧
    MachineHeap out (C.compactHeap r.heap collection.mark collection.frontier (r.next-collection.frontier)) (collection.mark+(r.next-collection.frontier)) ∧
    out.regs .ax = encodePtr (mapPtr (C.renumber collection.mark collection.frontier) r.root) ∧
    PtrInHeap (collection.mark+(r.next-collection.frontier)) (mapPtr (C.renumber collection.mark collection.frontier) r.root) ∧
    Represents (C.compactHeap r.heap collection.mark collection.frontier (r.next-collection.frontier)) (mapPtr (C.renumber collection.mark collection.frontier) r.root) collection.value ∧
    OldAgree collection.heap (C.compactHeap r.heap collection.mark collection.frontier (r.next-collection.frontier)) collection.mark ∧
    out.ip = loadWord machine .ss (machine.regs .sp+BitVec.ofNat 16 4) ∧
    out.regs .dx = loadWord machine .ss (machine.regs .sp+BitVec.ofNat 16 2) ∧
    out.regs .sp = machine.regs .sp+6 ∧
    (∀ address, CollectionOutside machine collection.mark r.next (collection.value.depth+1) address → out.memory address=machine.memory address) ∧
    out.segments = machine.segments ∧ out.flags.direction = machine.flags.direction ∧
    (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp → out.regs reg = machine.regs reg) ∧
    steps = 16+23*(r.next-collection.frontier)

/-- Readable regrouping retains every original guarantee and the same witnesses. -/
theorem clean_gc_execution_iff_original_contract (collection : GcCollection) (machine : MachineState) :
    (∃ execution, ExecutesGC machine execution ∧ ReturnsExpectedCollection collection execution ∧
      PreservesLispValue collection execution ∧ PreservesOldCells collection execution ∧
      ReturnsToCaller machine execution ∧ PreservesMachineFrame machine collection execution ∧
      HasExactInstructionCount collection execution) ↔ OriginalGcContract collection machine := by
  constructor
  · rintro ⟨execution, run, ⟨copied, logical, heap, root, bound⟩, value, old,
      ⟨returned, environment, stack⟩, ⟨frame, segments, direction, registers⟩, count⟩
    exact ⟨execution.copied, execution.final, execution.steps, copied, run, logical, heap,
      root, bound, value, old, returned, environment, stack, frame, segments, direction, registers, count⟩
  · rintro ⟨r, out, steps, copied, run, logical, heap, root, bound, value, old,
      returned, environment, stack, frame, segments, direction, registers, count⟩
    exact ⟨⟨r, out, steps⟩, run, ⟨copied, logical, heap, root, bound⟩, value, old,
      ⟨returned, environment, stack⟩, ⟨frame, segments, direction, registers⟩, count⟩

/-- The three readable premise groups are equivalent to every original premise. -/
theorem clean_gc_hypotheses_iff_original (collection : GcCollection) (machine : MachineState) :
    (ValidCollectionData collection ∧ MachineStartsAtGC machine collection ∧
      CollectionFitsResources machine collection) ↔
    (MachineHeap machine collection.heap collection.frontier ∧ HeapOrdered collection.heap ∧
      Represents collection.heap collection.root collection.value ∧ collection.mark ≤ collection.frontier ∧
      RuntimeCodeLoaded machine ∧ machine.ip = 448 ∧ machine.segments .cs = 0x7c0 ∧
      machine.segments .ss = 0x7c0 ∧ machine.segments .es = 0x7c0 ∧ machine.regs .bx = 2 ∧
      machine.flags.direction = false ∧ machine.regs .ax = encodePtr collection.root ∧
      PtrInHeap collection.frontier collection.root ∧
      loadWord machine .ss (machine.regs .sp) = encodeCell collection.mark ∧
      512 + 4 * (collection.value.depth + 1) ≤ (machine.regs .sp).toNat ∧
      (machine.regs .sp).toNat + 5 < 32768 ∧ collection.frontier + collection.value.cells < 8192) := by
  constructor
  · rintro ⟨data, start, resources⟩
    exact ⟨start.heap, data.ordered, data.represents, data.order, start.loaded, start.entry,
      start.cs, start.ss, start.es, start.bx, start.forward, start.root, data.rootBound,
      start.savedMark, resources.stack, resources.stackUpper, resources.capacity⟩
  · rintro ⟨heap, ordered, value, order, loaded, entry, cs, ss, es, bx, forward, root,
      bound, savedMark, stack, stackUpper, capacity⟩
    exact ⟨⟨ordered, value, order, bound⟩,
      ⟨heap, loaded, entry, cs, ss, es, bx, forward, root, savedMark⟩,
      ⟨stack, stackUpper, capacity⟩⟩

/-- The original 8086 collector preserves the represented Lisp value and full caller frame. -/
theorem original_interpreter_gc_correct
    (collection : GcCollection) -- Original heap, collection boundary, root and represented Lisp value.
    (machine : MachineState) -- The 8086 machine state before collection.
    (data : ValidCollectionData collection) -- Ordered source heap, represented root and original pointer/boundary bounds.
    (start : MachineStartsAtGC machine collection) -- Loaded code, original GC entry, RAM representation and calling convention.
    (resources : CollectionFitsResources machine collection) : -- Sufficient original stack and heap capacity.
    ∃ execution, -- One finite execution and a common final machine/copy result.
      ExecutesGC machine execution ∧ -- Actual original-model 8086 execution completes collection.
      ReturnsExpectedCollection collection execution ∧ -- Exact original copier/collection result, represented RAM and returned root.
      PreservesLispValue collection execution ∧ -- Relocation preserves the original Lisp value.
      PreservesOldCells collection execution ∧ -- Cells below the collection boundary remain unchanged.
      ReturnsToCaller machine execution ∧ -- Restore the caller address, saved environment and stack.
      PreservesMachineFrame machine collection execution ∧ -- Preserve the original outside-memory/register/segment/direction frame.
      HasExactInstructionCount collection execution := by -- Retain the original exact instruction count.
  apply (clean_gc_execution_iff_original_contract collection machine).mpr
  exact gc_collection_lisp_refines_budget start.heap data.ordered data.represents data.order
    start.loaded start.entry start.cs start.ss start.es start.bx start.forward start.root
    data.rootBound start.savedMark resources.stack resources.stackUpper resources.capacity

end SectorLisp.X86.OriginalInterpreter

#print axioms SectorLisp.X86.OriginalInterpreter.clean_gc_execution_iff_original_contract
#print axioms SectorLisp.X86.OriginalInterpreter.original_interpreter_gc_correct

#print axioms SectorLisp.X86.OriginalInterpreter.clean_gc_hypotheses_iff_original
