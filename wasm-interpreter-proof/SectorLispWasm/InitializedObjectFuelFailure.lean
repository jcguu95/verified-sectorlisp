import SectorLispWasm.ObjectFuelFailure
import SectorLispWasm.InitialBuiltins
import SectorLispWasm.RepairedEvaluatorProfiles

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Full object34 fuel exhaustion for all twelve actual initialized builtin
names, including fuel0 before hit34 and positive fuel after the real object tick.
Native/import bindings and stored name bytes come from the shipped initialized
module; no child run, recursive certificate or future state is an input. -/
theorem initialized_builtin_object_fuel_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (j offset : Nat) (name : List X86.Byte)
    (found : InitialBuiltins.records[j]?=some (offset,name))
    (registers : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (exhaustion : options.fuel≤name.length+1) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤524288) :
    BrowserFailedExecution b
      ⟨RepairedReader.BrowserWarmup.restored options,caller,
        [const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨printExhaustedStore (RepairedReader.Profiles.printer options).toPrintRuntime
          (RepairedReader.BrowserWarmup.restored options) options.fuel 0,
        nameWorld (if options.fuel=0 then w else hitWorld w 34) (name.take (options.fuel-1)),.abort 1 0⟩ := by
  let env := (RepairedReader.Profiles.printer options).toObjectRuntime
  have state : PrintRuntimeState env.toPrintRuntime options.fuel 0
      (RepairedReader.BrowserWarmup.restored options) InitialData.memory :=
    (RepairedReader.Profiles.printer_state options).toPrintRuntimeState
  by_cases zero : options.fuel=0
  · have state0 : PrintRuntimeState env.toPrintRuntime 0 0
        (RepairedReader.BrowserWarmup.restored options) InitialData.memory := by
      simpa only [zero] using state
    simpa [zero,printExhaustedStore,nameWorld] using
      object_zero_fuel_failure env b (RepairedReader.BrowserWarmup.restored options) caller
        InitialData.memory 0 (BitVec.ofNat 32 offset) (registerWord registers) w 4 state0 instanceEq (by rfl) (by rfl)
  · obtain ⟨stored,nonzero,finish⟩ := InitialBuiltins.names j offset name found
    have allNonzero : ∀ byte ∈ name,byte≠0 := by
      intro byte member
      obtain ⟨i,bound,value⟩ := List.mem_iff_getElem.mp member
      simpa only [value] using nonzero i bound
    simpa only [if_neg zero] using
      object_atom_recursive_fuel_failure env b (RepairedReader.BrowserWarmup.restored options)
        caller InitialData.memory options.fuel 0 offset registers name w state instanceEq stored allNonzero
        (by omega) (by rw [InitialData.memory_length];omega) (by omega) (by omega)
        4 (by rfl) (by rfl) noMutations outputRoom eventRoom

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_builtin_object_fuel_failure
