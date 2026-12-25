import SectorLispWasm.ObjectAtomFuelFailure
import SectorLispWasm.ListHead

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Actual list head fragment emits its marker before a constructed complete object/name fuel failure; saving local5 and all later tails stay suspended. -/
theorem list_head_atom_fuel_failure (env : ListRuntime) (b : HostBindings) (s : StoreRecord) (f : Frame)
    (m : Memory) (count fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (marker : X86.Byte) (name : List X86.Byte) (w : HostWorld)
    (state : ListRuntimeState env count fuel steps s m) (instEq : f.inst = env.inst)
    (savedHead : f.locs[3]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedRegisters : f.locs[2]? = some (.int32 (registerWord registers)))
    (savedMarker : f.locs[1]? = some (.int32 (extendedByte marker)))
    (stored : NameStored m offset name) (nonzero : ∀ byte ∈ name, byte ≠ 0)
    (atom : offset+name.length < 32768) (capacity : offset+name.length+1 ≤ lengthMem m)
    (exhaustion : fuel ≤ name.length+1) (noMutations : w.mutations = [])
    (abortAddress : Nat) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (outRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    BrowserFailedExecution b ⟨s,f,toEList listHead,w⟩
      ⟨printExhaustedStore env.toPrintRuntime s fuel steps,
        nameWorld (if fuel=0 then characterWorld w (extendedByte marker)
          else hitWorld (characterWorld w (extendedByte marker)) 34) (name.take (fuel-1)),.abort 1 0⟩ := by
  obtain ⟨argsActs,args,_⟩ := browser_run_of_reduceTrans
    (list_head_arguments s f (BitVec.ofNat 32 offset) (registerWord registers) (extendedByte marker)
      savedHead savedRegisters savedMarker) b w
  have length : (characterBytes (extendedByte marker)).length =
      (AssemblyPrinter.characterRequests browserPrintContext marker).length := by
    rw [character_request_bytes,List.length_map]
  obtain ⟨putActs,put⟩ := put_correct env.toPutRuntime b s f w (registerWord registers) (extendedByte marker)
    instEq state.funcs noMutations (by rw [length]; omega) (by rw [length]; omega)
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
      (AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144 := by
    simpa only [characterWorld,hitWorld,List.length_append,length] using outRoom
  have eventTail : (characterWorld w (extendedByte marker)).events.length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288 := by
    simpa only [characterWorld,hitWorld,List.length_append,List.length_map,length] using eventRoom
  have child := object_atom_fuel_failure env.toObjectRuntime b s f m fuel steps offset
    (AssemblyPrinter.putCharacter registers marker) name (characterWorld w (extendedByte marker))
    state.toPrintRuntimeState instEq stored nonzero atom capacity exhaustion abortAddress abortBinding
    abortClosure noMutations outTail eventTail
  exact ((child.append [.basic (.setLocal 5)]).before putExpanded').before args

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_head_atom_fuel_failure
