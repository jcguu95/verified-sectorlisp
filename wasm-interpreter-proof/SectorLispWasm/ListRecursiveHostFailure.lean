import SectorLispWasm.ObjectRecursiveHostFailure
import SectorLispWasm.ListNativeFuelFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Actual list head emits its marker and every successful name prefix before
an output/event failure in complete object34/name33. Local5 and tails stay pending. -/
theorem list_head_atom_host_limit_failure (env : ListRuntime) (b : HostBindings) (s : StoreRecord) (f : Frame)
    (m : Memory) (count fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (marker : X86.Byte)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (w : HostWorld) (event : Bool)
    (state : ListRuntimeState env count fuel steps s m) (instEq : f.inst=env.inst)
    (savedHead : f.locs[3]?=some (.int32 (BitVec.ofNat 32 offset)))
    (savedRegisters : f.locs[2]?=some (.int32 (registerWord registers)))
    (savedMarker : f.locs[1]?=some (.int32 (extendedByte marker)))
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+2≤fuel) (noMutations : w.mutations=[])
    (outRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,f,toEList listHead,w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+2))
        (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed) byte) := by
  obtain ⟨argsActs,args,_⟩ := browser_run_of_reduceTrans
    (list_head_arguments s f (BitVec.ofNat 32 offset) (registerWord registers) (extendedByte marker)
      savedHead savedRegisters savedMarker) b w
  have length : (characterBytes (extendedByte marker)).length =
      (AssemblyPrinter.characterRequests browserPrintContext marker).length := by
    rw [character_request_bytes,List.length_map]
  obtain ⟨putActs,put⟩ := put_correct env.toPutRuntime b s f w (registerWord registers) (extendedByte marker)
    instEq state.funcs noMutations (by rw [length];split at outRoom <;> omega) (by rw [length];omega)
  rw [put_registers_refine] at put
  have putExpanded := browser_run_append (browser_run_values put [.int32 (BitVec.ofNat 32 offset)])
    [.basic (.call 34),.basic (.setLocal 5)]
  have putExpanded' : BrowserRun b putActs
      ⟨s,f,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),const32 (extendedByte marker),
        .basic (.call 32),.basic (.call 34),.basic (.setLocal 5)],w⟩
      ⟨s,f,[const32 (BitVec.ofNat 32 offset),const32 (registerWord (AssemblyPrinter.putCharacter registers marker)),
        .basic (.call 34),.basic (.setLocal 5)],characterWorld w (extendedByte marker)⟩ := by
    simpa only [valuesBrowserConfig,appendBrowserConfig,vToEList,const32,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using putExpanded
  have outTail : (characterWorld w (extendedByte marker)).output.length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144 := by
    simpa only [characterWorld,hitWorld,List.length_append,length] using outRoom
  have eventTail : (characterWorld w (extendedByte marker)).events.length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length ≤ 524288 := by
    simpa only [characterWorld,hitWorld,List.length_append,List.length_map,length] using eventRoom
  have child := object_atom_recursive_host_limit_failure env.toObjectRuntime b s f m fuel steps offset
    (AssemblyPrinter.putCharacter registers marker) printed byte tailName (characterWorld w (extendedByte marker)) event
    state.toPrintRuntimeState instEq stored nonzero atom capacity enough noMutations outTail eventTail full
  exact ((child.append [.basic (.setLocal 5)]).before putExpanded').before args

/-- Whole native35 with ANY tail and an atomic head executes tick/CAR/CDR,
marker and all successful name prefix effects before a concrete host limit.
All object/name/list frames and tail branches remain suspended; initial heap,
memory/resource/no-mutation duties explicit, no supplied child failure/run. -/
theorem list_native_atom_head_host_limit_failure (env : ListRuntime) (b : HostBindings)
    (s : StoreRecord) (caller : Frame) (m : Memory) (heap : Heap)
    (index count fuel : Nat) (steps : I32) (offset : Nat) (tail : Ptr)
    (marker : X86.Byte) (registers : AssemblyPrinter.PrintRegisters)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (w : HostWorld) (event : Bool)
    (state : ListRuntimeState env count fuel steps s m) (instanceEq : caller.inst=env.inst)
    (heapStored : HeapStored heap count (memoryView m.data))
    (found : heap index=some (.atom offset,tail)) (allocated : index<count)
    (bound : 32768+4*index<4294967296) (fits : cellAddress index<4294967296)
    (cellCapacity : cellAddress index+8≤lengthMem m)
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+3≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,caller,listPrintCode index marker registers,w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s fuel steps (printed.length+3))
        (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed) byte) := by
  have positive : 0<fuel := by omega
  let entry := listPrintEntry env index marker registers
  let ready := listFields entry (.atom offset) tail
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  have state1 : ListRuntimeState env count (fuel-1) (steps+1) s1 m := state.afterTick positive
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (list_native_prefix env s caller m heap index count fuel steps (extendedByte marker)
      (registerWord registers) (.atom offset) tail state instanceEq positive heapStored found allocated
      bound fits cellCapacity) b w
  have headFailure := list_head_atom_host_limit_failure env b s1 ready m count (fuel-1) (steps+1)
    offset registers marker printed byte tailName w event state1 rfl
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame,runtimeWord,SlispCompiler.pointerWord])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame])
    (by simp [ready,entry,listFields,listPrintEntry,setLocalFrame]) stored nonzero atom capacity
    (by omega) noMutations outputRoom eventRoom full
  have wrapped := (((headFailure.append listPrintSuffix).label 1 []).native caller 1)
  have wrapped' : BrowserFailedExecution b
      ⟨s1,caller,[.local 1 ready [.label 1 [] (toEList listAfterFields)]],w⟩
      (nameHostFault event (printPrefixStore env.toPrintRuntime s1 (fuel-1) (steps+1) (printed.length+2))
        (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) printed) byte) := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,list_after_fields_exact,
      listPrintSuffix,toEList,List.map_append,List.append_assoc,List.nil_append] using wrapped
  simpa only [printPrefixStore,s1,listPrintCode,ready,entry,listPrintEntry] using wrapped'.before pre

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_head_atom_host_limit_failure
#print axioms SectorLisp.WasmBridge.list_native_atom_head_host_limit_failure
