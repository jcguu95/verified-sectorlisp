import SectorLispWasm.Execution

namespace SectorLisp.WasmBridge
open Wasm

/-- In-bounds Wasm list replacement agrees with Lean's non-growing list update. -/
theorem updateListAt_eq_set {α : Type} (xs : List α) (k : Nat) (v : α)
    (h : k < xs.length) : updateListAt xs k v = xs.set k v := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => simp [updateListAt]
    | succ k =>
      simpa [updateListAt, List.set] using congrArg (List.cons x) (ih k (by simpa using h))

/-- The exact global update retains the original mutability and all other store fields. -/
def writeGlobal (s : StoreRecord) (k : Nat) (g : Global) (v : Wasm.Value) : StoreRecord :=
  {s with globals := s.globals.set k {g with val := v}}

theorem global_write_success (s : StoreRecord) (inst : Instance) (j k : Nat)
    (g : Global) (v : Wasm.Value)
    (index : inst.globs[j]? = some k) (found : s.globals[k]? = some g) :
    supdateGlob s inst j v = some (writeGlobal s k g v) := by
  have hk : k < s.globals.length := by
    by_cases h : k < s.globals.length
    · exact h
    have hn := List.getElem?_eq_none (l := s.globals) (i := k) (by omega)
    rw [found] at hn
    contradiction
  simp [supdateGlob, sglobInd, optionBind, index, supdateGlobS, found,
    updateListAt_eq_set s.globals k {g with val := v} hk, writeGlobal]

theorem global_write_lookup (s : StoreRecord) (k : Nat) (g : Global) (v : Wasm.Value)
    (found : s.globals[k]? = some g) :
    (writeGlobal s k g v).globals[k]? = some {g with val := v} := by
  have hk : k < s.globals.length := by
    by_cases h : k < s.globals.length
    · exact h
    have hn := List.getElem?_eq_none (l := s.globals) (i := k) (by omega)
    rw [found] at hn
    contradiction
  simpa only [writeGlobal] using List.getElem?_set_self hk

theorem global_write_other (s : StoreRecord) (k j : Nat) (g : Global) (v : Wasm.Value)
    (different : k ≠ j) :
    (writeGlobal s k g v).globals[j]? = s.globals[j]? := by
  simp [writeGlobal, different]

/-- Actual set_global instruction under concrete index and store lookup premises. -/
theorem global_write_step (s : StoreRecord) (f : Frame) (j k : Nat)
    (g : Global) (v : Wasm.Value)
    (index : f.inst.globs[j]? = some k) (found : s.globals[k]? = some g) :
    Reduce s f [.basic (.const v),.basic (.setGlobal j)]
      (writeGlobal s k g v) f [] :=
  Reduce.setGlobal (global_write_success s f.inst j k g v index found)

/-- Read a global with an explicit index binding, rather than assuming its value. -/
theorem global_read_step (s : StoreRecord) (f : Frame) (j k : Nat) (g : Global)
    (index : f.inst.globs[j]? = some k) (found : s.globals[k]? = some g) :
    Reduce s f [.basic (.getGlobal j)] s f [.basic (.const g.val)] := by
  apply Reduce.getGlobal
  simp [sglobVal, sglob, sglobInd, optionBind, index, found]

/-- The global arithmetic/update sequence used twice in tick. -/
def globalModify (j : Nat) (op : BinopI) (rhs : I32) : List AdministrativeInstruction :=
  [.basic (.getGlobal j),const32 rhs,.basic (.binop .i32 (.i op)),.basic (.setGlobal j)]

theorem global_modify_execution (s : StoreRecord) (f : Frame) (j k : Nat)
    (g : Global) (a rhs result : I32) (op : BinopI)
    (index : f.inst.globs[j]? = some k) (found : s.globals[k]? = some g)
    (value : g.val = .int32 a)
    (arithmetic : appBinop (.i op) (.int32 a) (.int32 rhs) = some (.int32 result)) :
    ReduceTrans (s,f,globalModify j op rhs)
      (writeGlobal s k g (.int32 result),f,[]) := by
  let bin : AdministrativeInstruction := .basic (.binop .i32 (.i op))
  let put : AdministrativeInstruction := .basic (.setGlobal j)
  have h1 : ReduceTuple (s,f,globalModify j op rhs)
      (s,f,[const32 a,const32 rhs,bin,put]) := by
    simpa only [ReduceTuple, globalModify, bin, put, value, const32,
      List.cons_append, List.nil_append] using
      reduce_append (global_read_step s f j k g index found) [const32 rhs,bin,put]
  have h2 : ReduceTuple (s,f,[const32 a,const32 rhs,bin,put])
      (s,f,[const32 result,put]) := by
    simpa only [ReduceTuple, bin, const32, List.cons_append, List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.binopSuccess rfl rfl rfl arithmetic)) [put]
  have h3 : ReduceTuple (s,f,[const32 result,put])
      (writeGlobal s k g (.int32 result),f,[]) :=
    global_write_step s f j k g (.int32 result) index found
  exact .tail (.tail (.tail .refl h1) h2) h3

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.updateListAt_eq_set
#print axioms SectorLisp.WasmBridge.global_write_success
#print axioms SectorLisp.WasmBridge.global_write_lookup
#print axioms SectorLisp.WasmBridge.global_write_other
#print axioms SectorLisp.WasmBridge.global_write_step
#print axioms SectorLisp.WasmBridge.global_read_step

#print axioms SectorLisp.WasmBridge.global_modify_execution
