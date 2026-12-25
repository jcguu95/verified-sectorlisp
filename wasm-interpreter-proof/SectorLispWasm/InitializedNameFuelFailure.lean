import SectorLispWasm.NameFuelFailure
import SectorLispWasm.InitialBuiltins
import SectorLispWasm.RepairedEvaluatorProfiles

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Complete native33 fuel exhaustion for each of the twelve actual initialized
builtin spellings, including appended LAMBDA. The decoded memory and runtime
bindings are derived from the shipped module and proved restored constructor.
Initial fuel and host capacities exclude competing failures; no future run,
memory representation certificate or recursive failure is an input. -/
theorem initialized_builtin_name_fuel_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (j offset : Nat) (name : List X86.Byte)
    (found : InitialBuiltins.records[j]?=some (offset,name))
    (registers : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (exhaustion : options.fuel≤name.length) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length≤524288) :
    BrowserFailedExecution b
      ⟨RepairedReader.BrowserWarmup.restored options,caller,
        [const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      ⟨printExhaustedStore (RepairedReader.Profiles.printer options).toPrintRuntime
          (RepairedReader.BrowserWarmup.restored options) options.fuel 0,
        nameWorld w (name.take options.fuel),.abort 1 0⟩ := by
  obtain ⟨stored,nonzero,finish⟩ := InitialBuiltins.names j offset name found
  have allNonzero : ∀ byte ∈ name,byte≠0 := by
    intro byte member
    obtain ⟨i,bound,value⟩ := List.mem_iff_getElem.mp member
    simpa only [value] using nonzero i bound
  exact name_recursive_fuel_failure (RepairedReader.Profiles.printer options).toPrintRuntime b
    (RepairedReader.BrowserWarmup.restored options) caller InitialData.memory options.fuel 0 offset
    registers name w 4 (by rfl) (by rfl)
    (RepairedReader.Profiles.printer_state options).toPrintRuntimeState instanceEq stored allNonzero
    (by omega) (by rw [InitialData.memory_length];omega) exhaustion noMutations outputRoom eventRoom

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_builtin_name_fuel_failure
