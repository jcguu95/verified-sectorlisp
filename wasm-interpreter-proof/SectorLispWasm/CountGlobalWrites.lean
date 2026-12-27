import SectorLispWasm.RepairedWholeModule

namespace SectorLisp.WasmBridge.CountGlobalWrites
open Wasm
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/- Traverse every nested block, loop and both if branches. Calls are classified
at the called module body separately; this is a static write-site certificate,
not a claim that an arbitrary machine execution preserves the count bound. -/
mutual
  def instructionWrites (index : Nat) : BasicInstruction → Bool
    | .setGlobal target => decide (target=index)
    | .block _ body => expressionWrites index body
    | .loop _ body => expressionWrites index body
    | .if_ _ yes no => expressionWrites index yes || expressionWrites index no
    | _ => false

  def expressionWrites (index : Nat) : Wasm.Expr → Bool
    | [] => false
    | instruction::rest => instructionWrites index instruction || expressionWrites index rest
end

/-- Function indices include the module's imported host functions. -/
def nativeWriters (module : Wasm.Module) (global : Nat) : List Nat :=
  module.funcs.zipIdx.filterMap fun entry =>
    if expressionWrites global entry.1.body then some (module.imports.length+entry.2) else none

/-- Every nested instruction of every shipped native body has been checked.
Only the actual alloc12 and collect16 bodies write the count global. -/
theorem count_writers : nativeWriters RepairedImage.module 1=[12,16] := by
  decide +kernel

/-- The same classification applies to the full decoder output of the exact
shipped byte image, using the existing kernel whole-module decoding theorem. -/
theorem decoded_count_writers :
    (Decoder.decode RepairedImage.bytes).map (fun module=>nativeWriters module 1)=.ok [12,16] := by
  rw [RepairedWholeModule.decoded]
  exact congrArg Except.ok count_writers

end SectorLisp.WasmBridge.CountGlobalWrites
#print axioms SectorLisp.WasmBridge.CountGlobalWrites.count_writers
#print axioms SectorLisp.WasmBridge.CountGlobalWrites.decoded_count_writers
