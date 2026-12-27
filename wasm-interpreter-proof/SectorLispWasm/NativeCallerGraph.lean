import SectorLispWasm.ReachableNativeWriters

namespace SectorLisp.WasmBridge.NativeCallerGraph
open Wasm
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

mutual
  def instructionCalls (target : Nat) : BasicInstruction → Bool
    | .call index => decide (index=target)
    | .block _ body => expressionCalls target body
    | .loop _ body => expressionCalls target body
    | .if_ _ yes no => expressionCalls target yes || expressionCalls target no
    | _ => false
  def expressionCalls (target : Nat) : Wasm.Expr → Bool
    | [] => false
    | first::rest => instructionCalls target first || expressionCalls target rest
end
mutual
  def instructionIndirect : BasicInstruction → Bool
    | .callIndirect _ => true
    | .block _ body => expressionIndirect body
    | .loop _ body => expressionIndirect body
    | .if_ _ yes no => expressionIndirect yes || expressionIndirect no
    | _ => false
  def expressionIndirect : Wasm.Expr → Bool
    | [] => false
    | first::rest => instructionIndirect first || expressionIndirect rest
end

def nativeCalls (target : Nat) : FunctionClosure → Bool
  | .funcNative _ _ _ body => expressionCalls target body
  | .funcHost _ _ => false

def nativeIndirect : FunctionClosure → Bool
  | .funcNative _ _ _ body => expressionIndirect body
  | .funcHost _ _ => false

def callerAddresses (funcs : List FunctionClosure) (target : Nat) : List Nat :=
  funcs.zipIdx.filterMap fun entry => if nativeCalls target entry.1 then some entry.2 else none

def indirectAddresses (funcs : List FunctionClosure) : List Nat :=
  funcs.zipIdx.filterMap fun entry => if nativeIndirect entry.1 then some entry.2 else none

/-- Every body and nested branch in the actual allocated closure table is
checked: application20 is the only direct caller of collect16. -/
theorem collect_callers : callerAddresses RepairedInitialization.allocated.funcs 16=[20] := by
  decide +kernel

/-- Complete direct allocator callers are pairlis14, copy15, evlis17, apply19
and read_list30. This is the full closure table, not selected profiles. -/
theorem allocation_callers : callerAddresses RepairedInitialization.allocated.funcs 12=[14,15,17,19,30] := by
  decide +kernel

/-- Eval22 is the only allocated native body containing an indirect call,
including all nested branches/loops/blocks. Active code origin is separate. -/
theorem indirect_callers : indirectAddresses RepairedInitialization.allocated.funcs=[22] := by
  decide +kernel

private theorem prefix_funcs (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    current.store.funcs=RepairedInitialization.allocated.funcs :=
  (StoreFunctionFrames.browser_run_funcs b actions _ current run).trans
    (RepairedReader.BrowserWarmup.restored_state options).funcs

/-- The available native-body collect caller graph is unchanged at every
actual prefix, for every accepted restored-constructor option. -/
theorem prefix_collect_callers (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    callerAddresses current.store.funcs 16=[20] := by
  rw [prefix_funcs options b caller code world actions current run]
  exact collect_callers

/-- The entire available allocator caller graph remains the same at every
actual prefix. This does not identify the origin of arbitrary initial code. -/
theorem prefix_allocation_callers (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    callerAddresses current.store.funcs 12=[14,15,17,19,30] := by
  rw [prefix_funcs options b caller code world actions current run]
  exact allocation_callers

/-- Eval22 remains the only available native body with an indirect call.
This does not assert that arbitrary initial code is native module code. -/
theorem prefix_indirect_callers (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,code,world⟩ current) :
    indirectAddresses current.store.funcs=[22] := by
  rw [prefix_funcs options b caller code world actions current run]
  exact indirect_callers

end SectorLisp.WasmBridge.NativeCallerGraph
#print axioms SectorLisp.WasmBridge.NativeCallerGraph.collect_callers
#print axioms SectorLisp.WasmBridge.NativeCallerGraph.allocation_callers
#print axioms SectorLisp.WasmBridge.NativeCallerGraph.indirect_callers
#print axioms SectorLisp.WasmBridge.NativeCallerGraph.prefix_collect_callers
#print axioms SectorLisp.WasmBridge.NativeCallerGraph.prefix_allocation_callers
#print axioms SectorLisp.WasmBridge.NativeCallerGraph.prefix_indirect_callers
