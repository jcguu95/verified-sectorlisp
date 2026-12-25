import SectorLispWasm.ListHeadFuelFailure
import SectorLispWasm.PrintHeadPhase

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Whole native35 with arbitrary tail and an atomic head reaches fuel exhaustion
only after actual tick/CAR/CDR reads and marker output. Complete object/name
failure is constructed, retaining all earlier effects while every tail branch
and local5 save stay suspended. Only initial heap/name/runtime inputs are given. -/
theorem list_native_atom_head_fuel_failure (env : ListRuntime) (b : HostBindings)
    (s : StoreRecord) (caller : Frame) (m : Memory) (heap : Heap)
    (index count fuel : Nat) (steps : I32) (offset : Nat) (tail : Ptr)
    (marker : X86.Byte) (registers : AssemblyPrinter.PrintRegisters) (name : List X86.Byte) (w : HostWorld)
    (state : ListRuntimeState env count fuel steps s m) (instanceEq : caller.inst=env.inst)
    (positive : 0<fuel) (heapStored : HeapStored heap count (memoryView m.data))
    (found : heap index=some (.atom offset,tail)) (allocated : index<count)
    (bound : 32768+4*index<4294967296) (fits : cellAddress index<4294967296)
    (cellCapacity : cellAddress index+8≤lengthMem m)
    (stored : NameStored m offset name) (nonzero : ∀ byte ∈ name,byte≠0)
    (atom : offset+name.length<32768) (capacity : offset+name.length+1≤lengthMem m)
    (exhaustion : fuel≤name.length+2)
    (abortAddress : Nat) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length≤524288) :
    BrowserFailedExecution b
      ⟨s,caller,listPrintCode index marker registers,w⟩
      ⟨printExhaustedStore env.toPrintRuntime s fuel steps,
        nameWorld (if fuel-1=0 then characterWorld w (extendedByte marker)
          else hitWorld (characterWorld w (extendedByte marker)) 34) (name.take (fuel-2)),.abort 1 0⟩ := by
  let entry := listPrintEntry env index marker registers
  let ready := listFields entry (.atom offset) tail
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  have state1 : ListRuntimeState env count (fuel-1) (steps+1) s1 m := state.afterTick positive
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (list_native_prefix env s caller m heap index count fuel steps (extendedByte marker)
      (registerWord registers) (.atom offset) tail state instanceEq positive heapStored found allocated
      bound fits cellCapacity) b w
  have headFailure := list_head_atom_fuel_failure env b s1 ready m count (fuel-1) (steps+1)
    offset registers marker name w state1 rfl
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame,runtimeWord,SlispCompiler.pointerWord])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame]) stored nonzero atom capacity
    (by omega) noMutations abortAddress abortBinding abortClosure outputRoom eventRoom
  have wrapped := (((headFailure.append listPrintSuffix).label 1 []).native caller 1)
  have wrapped' : BrowserFailedExecution b
      ⟨s1,caller,[.local 1 ready [.label 1 [] (toEList listAfterFields)]],w⟩
      ⟨printExhaustedStore env.toPrintRuntime s1 (fuel-1) (steps+1),
        nameWorld (if fuel-1=0 then characterWorld w (extendedByte marker)
          else hitWorld (characterWorld w (extendedByte marker)) 34) (name.take (fuel-1-1)),.abort 1 0⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,list_after_fields_exact,
      listPrintSuffix,toEList,List.map_append,List.append_assoc,List.nil_append] using wrapped
  have failed := wrapped'.before pre
  have exhausted : printExhaustedStore env.toPrintRuntime s fuel steps =
      printExhaustedStore env.toPrintRuntime s1 (fuel-1) (steps+1) := by
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  simpa only [exhausted,Nat.sub_sub,show 1+1=2 by rfl,listPrintCode,ready,entry,listPrintEntry] using failed

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_native_atom_head_fuel_failure
