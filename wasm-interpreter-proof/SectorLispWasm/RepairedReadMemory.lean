import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.ReadMemoryFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Reader memory represents the old ordered names and independent source cons heap. -/
structure ReadMemory (env : ReadRuntime) (heap : SectorLisp.Heap) (count finish : Nat)
    (dynamic : List (Nat × List X86.Byte)) (m : Memory) : Prop where
  builtinNames : InternNamesStored m 0 env.builtins
  dynamicNames : InternDynamicStored m 0 finish (InitialBuiltins.originalRecords++dynamic)
  builtinBefore : ∀ (j offset : Nat) (name : List X86.Byte), env.builtins[j]?= some (offset,name) → offset+name.length<finish
  heap : HeapStored heap count (memoryView m.data)
  atomMemory : 65536≤lengthMem m
  heapCapacity : ∀ index,index<count → SlispCompiler.Wasm.cellAddress index+8≤lengthMem m
  /-- Unallocated atom bytes remain the actual initialized zero suffix. -/
  atomTail : ∀ address, finish≤address → address<32768 → memoryView m.data address=0

/-- Intern's source frontier and records have an exact physical representation, preserving the heap. -/
theorem ReadMemory.afterIntern {env : ReadRuntime} {heap : SectorLisp.Heap} {count finish : Nat}
    {dynamic : List (Nat × List X86.Byte)} {m : Memory} (memory : ReadMemory env heap count finish dynamic m)
    (token : List X86.Byte) (nonzero : NoNul token)
    (newBound : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic)=none → finish+token.length+1≤32768) :
    ∃ dynamicResult,
      (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).records=InitialBuiltins.originalRecords++dynamicResult ∧
      ReadMemory env heap count (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).finish dynamicResult
        (internResultMemory m token (InitialBuiltins.originalRecords++dynamic) finish) := by
  cases lookup : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic) with
  | some symbol =>
    exact ⟨dynamic,by simp only [X86.internName,lookup],
      by simpa only [internResultMemory,X86.internName,lookup] using memory⟩
  | none =>
    have atom := newBound lookup
    have room : finish+token.length+1≤lengthMem m := by have page:=memory.atomMemory; omega
    refine ⟨dynamic++[(finish,token)],?_,?_⟩
    · simp only [X86.internName,lookup,List.append_assoc]
    · simp only [internResultMemory,X86.internName,lookup]
      refine ⟨memory.builtinNames.created finish token memory.builtinBefore room atom,
        (by simpa only [List.append_assoc] using memory.dynamicNames.appendCreated token nonzero room atom),?_,
        intern_created_heap memory.heap finish token room atom,?_,?_,?_⟩
      · intro j offset name found
        have before:=memory.builtinBefore j offset name found; omega
      · rw [internCreatedMemory_length m finish token room]; exact memory.atomMemory
      · intro index before
        rw [internCreatedMemory_length m finish token room]; exact memory.heapCapacity index before
      · intro address afterEnd below
        rw [internCreatedMemory_outside m finish token room address (Or.inr afterEnd)]
        exact memory.atomTail address (by omega) below

/-- Complete scanner preservation retains names, pointer table, heap and initial atom capacity.
The frame and capacity properties are proved by scan_correct from actual scanner execution. -/
theorem ReadMemory.afterScan {env : ReadRuntime} {heap : SectorLisp.Heap} {count finish scratch : Nat}
    {dynamic : List (Nat × List X86.Byte)} {m m' : Memory}
    (memory : ReadMemory env heap count finish dynamic m) (frame : ScanPreserves m m' scratch)
    (growth : lengthMem m≤lengthMem m') (frontier : finish≤scratch)
    (table : 32768+4*env.builtins.length≤scratch)
    (heapBelow : ∀ index, index<count → cellAddress index+8≤scratch) :
    ReadMemory env heap count finish dynamic m' := by
  refine ⟨memory.builtinNames.afterScan frame (by omega) ?_,memory.dynamicNames.afterScan frame frontier,
    memory.builtinBefore,frame.heap memory.heap heapBelow,?_,?_,?_⟩
  · intro j offset name found
    have below:=memory.builtinBefore j offset name found; omega
  · exact Nat.le_trans memory.atomMemory growth
  · intro index before; exact Nat.le_trans (memory.heapCapacity index before) growth
  · intro address afterEnd below
    rw [frame address (by omega)]
    exact memory.atomTail address afterEnd below

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadMemory.afterIntern

#print axioms SectorLisp.WasmBridge.RepairedReader.ReadMemory.afterScan
