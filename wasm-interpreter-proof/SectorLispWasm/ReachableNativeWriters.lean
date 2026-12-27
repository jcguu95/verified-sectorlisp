import SectorLispWasm.StoreFunctionFrames
import SectorLispWasm.CountGlobalWrites

namespace SectorLisp.WasmBridge.ReachableNativeWriters
open Wasm
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Inspect a real allocated closure, including every nested instruction. -/
def writesAt (funcs : List FunctionClosure) (global address : Nat) : Bool :=
  match funcs[address]? with
  | some (.funcNative _ _ _ body) => CountGlobalWrites.expressionWrites global body
  | _ => false

def writerAddresses (funcs : List FunctionClosure) (global : Nat) : List Nat :=
  (List.range funcs.length).filter (writesAt funcs global)

def nativeAt (ownerInst : Instance) : FunctionClosure → Bool
  | .funcNative actual _ _ _ => decide (actual=ownerInst)
  | .funcHost _ _ => true

def nativeInstances (funcs : List FunctionClosure) (ownerInst : Instance) : Bool :=
  funcs.all (nativeAt ownerInst)

/-- The entire actually allocated function table has only two direct count
writers, not just a selected source body list. -/
theorem allocated_writers : writerAddresses RepairedInitialization.allocated.funcs 1=[12,16] := by
  decide +kernel

/-- Every allocated native closure uses the actual initialized instance. -/
theorem allocated_instances :
    nativeInstances RepairedInitialization.allocated.funcs RepairedInitialization.inst=true := by
  decide +kernel

private theorem restored_funcs (options : RepairedReader.BrowserWarmup.Options) :
    (RepairedReader.BrowserWarmup.restored options).funcs=RepairedInitialization.allocated.funcs :=
  (RepairedReader.BrowserWarmup.restored_state options).funcs

private theorem prefix_funcs (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    current.store.funcs=RepairedInitialization.allocated.funcs :=
  (StoreFunctionFrames.browser_run_funcs b actions _ current run).trans (restored_funcs options)

/-- At every actual prefix, the available native count-writing closures remain
exactly alloc12 and collect16, for every accepted constructor option. -/
theorem prefix_writers (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    writerAddresses current.store.funcs 1=[12,16] := by
  rw [prefix_funcs options b caller code world actions current run]
  exact allocated_writers

/-- All native closures available at any actual prefix use the same actual
initialized instance. No caller/frame-instance premise is introduced. -/
theorem prefix_instances (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    nativeInstances current.store.funcs RepairedInitialization.inst=true := by
  rw [prefix_funcs options b caller code world actions current run]
  exact allocated_instances

/-- Any real closure lookup whose body writes count is at address12 or16.
The premise is a concrete lookup and body syntax, not a callee correctness/run
assumption. This does not yet identify the active origin of arbitrary code. -/
theorem writing_lookup (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current)
    (address : Nat) (ownerInst : Instance) (tf : FunctionType) (locals : List ValueType)
    (body : Wasm.Expr) (lookup : current.store.funcs[address]?=some (.funcNative ownerInst tf locals body))
    (writes : CountGlobalWrites.expressionWrites 1 body=true) : address=12 ∨ address=16 := by
  have bounded : address<current.store.funcs.length := by
    by_cases bounded : address<current.store.funcs.length
    · exact bounded
    · have missing := List.getElem?_eq_none (l:=current.store.funcs) (i:=address) (by omega)
      rw [lookup] at missing
      contradiction
  have selected : writesAt current.store.funcs 1 address=true := by simp [writesAt,lookup,writes]
  have member : address∈writerAddresses current.store.funcs 1 :=
    List.mem_filter.mpr ⟨List.mem_range.mpr bounded,selected⟩
  rw [prefix_writers options b caller code world actions current run] at member
  simpa using member

/-- Any native closure fetched at an actual prefix has the exact initialized
instance, including local/global/function address maps. -/
theorem native_lookup_instance (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current)
    (address : Nat) (ownerInst : Instance) (tf : FunctionType) (locals : List ValueType)
    (body : Wasm.Expr) (lookup : current.store.funcs[address]?=some (.funcNative ownerInst tf locals body)) :
    ownerInst=RepairedInitialization.inst := by
  have all : current.store.funcs.all (nativeAt RepairedInitialization.inst)=true :=
    prefix_instances options b caller code world actions current run
  have property := List.all_eq_true.mp all (.funcNative ownerInst tf locals body) (List.mem_of_getElem? lookup)
  simpa [nativeAt] using property

end SectorLisp.WasmBridge.ReachableNativeWriters
#print axioms SectorLisp.WasmBridge.ReachableNativeWriters.allocated_writers
#print axioms SectorLisp.WasmBridge.ReachableNativeWriters.allocated_instances
#print axioms SectorLisp.WasmBridge.ReachableNativeWriters.prefix_writers
#print axioms SectorLisp.WasmBridge.ReachableNativeWriters.prefix_instances
#print axioms SectorLisp.WasmBridge.ReachableNativeWriters.writing_lookup
#print axioms SectorLisp.WasmBridge.ReachableNativeWriters.native_lookup_instance
