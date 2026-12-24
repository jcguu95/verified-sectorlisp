import Wasm.Opsem
import SlispCompiler.Wasm.Representation

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def const32 (x : I32) : AdministrativeInstruction := .basic (.const (.int32 x))

theorem encoded_eq {p q : Ptr} (hp : Encodable p) (hq : Encodable q) :
    (runtimeWord p == runtimeWord q) = decide (p = q) := by
  by_cases h : p = q
  · subst q; simp
  · have hn : runtimeWord p ≠ runtimeWord q := fun he => h (runtimeWord_injective hp hq he)
    simp [hn, h]

/-- Actual i32.eq reduction on encoded Lisp pointers, not source evaluation. -/
theorem eq_step {p q : Ptr} (hp : Encodable p) (hq : Encodable q) :
    ReduceSimple [const32 (runtimeWord p), const32 (runtimeWord q),
      .basic (.relop .i32 (.i .eq))]
      [const32 (wasmBool (decide (p = q)))] := by
  have step := ReduceSimple.relop (v1 := .int32 (runtimeWord p))
    (v2 := .int32 (runtimeWord q)) (t := .i32) (op := .i .eq) rfl rfl rfl
  simpa only [appRelop, appRelopI, Int.ieq, encoded_eq hp hq, const32] using step

def atomBool : Ptr → Bool
  | .atom _ => true
  | .cell _ => false

theorem encoded_atom {p : Ptr} (hp : Encodable p) :
    Int.iltU (runtimeWord p) (32768 : I32) = atomBool p := by
  change decide ((runtimeWord p).toNat < (32768 : I32).toNat) = _
  rw [runtimeWord_toNat hp]
  cases p with
  | atom s => simpa [atomBool, SlispCompiler.pointerWord, Encodable] using hp
  | cell a => simp [atomBool, SlispCompiler.pointerWord]

/-- Actual unsigned tag test used by the runtime's ATOM branch. -/
theorem atom_step {p : Ptr} (hp : Encodable p) :
    ReduceSimple [const32 (runtimeWord p), const32 32768,
      .basic (.relop .i32 (.i (.lt .u)))]
      [const32 (wasmBool (atomBool p))] := by
  have step := ReduceSimple.relop (v1 := .int32 (runtimeWord p))
    (v2 := .int32 32768) (t := .i32) (op := .i (.lt .u)) rfl rfl rfl
  simpa only [appRelop, appRelopI, encoded_atom hp, const32] using step

/-- The reduction also preserves the actual machine store and frame. -/
theorem eq_machine_step {p q : Ptr} (hp : Encodable p) (hq : Encodable q)
    (s : StoreRecord) (f : Frame) :
    Reduce s f [const32 (runtimeWord p), const32 (runtimeWord q),
      .basic (.relop .i32 (.i .eq))]
      s f [const32 (wasmBool (decide (p = q)))] :=
  .simple (eq_step hp hq)

theorem atom_machine_step {p : Ptr} (hp : Encodable p)
    (s : StoreRecord) (f : Frame) :
    Reduce s f [const32 (runtimeWord p), const32 32768,
      .basic (.relop .i32 (.i (.lt .u)))]
      s f [const32 (wasmBool (atomBool p))] :=
  .simple (atom_step hp)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.encoded_eq
#print axioms SectorLisp.WasmBridge.eq_step
#print axioms SectorLisp.WasmBridge.encoded_atom
#print axioms SectorLisp.WasmBridge.atom_step

#print axioms SectorLisp.WasmBridge.eq_machine_step
#print axioms SectorLisp.WasmBridge.atom_machine_step
