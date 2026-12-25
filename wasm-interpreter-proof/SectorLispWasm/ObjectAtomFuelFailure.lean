import SectorLispWasm.ObjectFuelFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Full atom object34 fuel failure includes both entry fuel0 and exhaustion
inside recursive name33; the two cases retain their exact distinct hit worlds. -/
theorem object_atom_fuel_failure (env : ObjectRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (offset : Nat)
    (registers : AssemblyPrinter.PrintRegisters) (name : List X86.Byte) (w : HostWorld)
    (state : PrintRuntimeState env.toPrintRuntime fuel steps s m) (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset name) (nonzero : ∀ byte ∈ name,byte≠0)
    (atom : offset+name.length<32768) (capacity : offset+name.length+1≤lengthMem m)
    (exhaustion : fuel≤name.length+1)
    (abortAddress : Nat) (abortBinding : env.inst.funcs[4]?=some abortAddress)
    (abortClosure : env.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤524288) :
    BrowserFailedExecution b
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨printExhaustedStore env.toPrintRuntime s fuel steps,
        nameWorld (if fuel=0 then w else hitWorld w 34) (name.take (fuel-1)),.abort 1 0⟩ := by
  by_cases zero : fuel=0
  · subst fuel
    simpa [printExhaustedStore,nameWorld] using object_zero_fuel_failure env b s caller m steps
      (BitVec.ofNat 32 offset) (registerWord registers) w abortAddress state instanceEq abortBinding abortClosure
  · simpa only [if_neg zero] using object_atom_recursive_fuel_failure env b s caller m fuel steps
      offset registers name w state instanceEq stored nonzero atom capacity (by omega) (by omega)
      abortAddress abortBinding abortClosure noMutations outputRoom eventRoom

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_atom_fuel_failure
