import SectorLispWasm.ParserComposition
namespace SectorLisp.WasmBridge.ParserWindows
open Wasm Wasm.Binary
/-- Structural cursor identity retains the underlying bytes AND absolute bounds.
Content-only ByteSlice BEq is insufficient to replace a parser cursor. -/
def key (s : ByteSlice) : ByteArray × Nat × Nat := (s.byteArray,s.start,s.stop)
theorem key_injective : Function.Injective key := by
  intro a b h
  cases a with
  | mk a =>
    cases b with
    | mk b =>
      cases a
      cases b
      simp [key,ByteSlice.byteArray,ByteSlice.start,ByteSlice.stop] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      rfl
/-- Structural equality is reflected by the three actual cursor fields. -/
theorem eq_iff_key (a b : ByteSlice) : a=b ↔ key a=key b :=
  ⟨fun h=>congrArg key h,fun h=>key_injective h⟩
/-- A raw success can feed the next parser, preserving the EXACT remaining cursor. -/
theorem bind_success {α β : Type} (p : Reader α) (q : α → Reader β)
    (s t u : ByteSlice) (x : α) (y : β)
    (head : p s=.ok (x,t)) (tail : q x t=.ok (y,u)) :
    (do let x ← p; q x) s=.ok (y,u) := by
  simp [Bind.bind,StateT.bind,Except.bind,head,tail]
/-- Raw reader success plus empty suffix yields a complete payload certificate. -/
theorem complete_success {α : Type} (p : Reader α) (s t : ByteSlice) (x : α)
    (parsed : p s=.ok (x,t)) (empty : t.size=0) : complete p s=.ok x := by
  exact complete_iff.mpr ⟨t,parsed,empty⟩
end SectorLisp.WasmBridge.ParserWindows
#print axioms SectorLisp.WasmBridge.ParserWindows.key_injective
#print axioms SectorLisp.WasmBridge.ParserWindows.bind_success
#print axioms SectorLisp.WasmBridge.ParserWindows.complete_success

#print axioms SectorLisp.WasmBridge.ParserWindows.eq_iff_key
