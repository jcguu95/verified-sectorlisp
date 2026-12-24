import SectorLispWasm.CellMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- A proved frame rule for sequential instruction continuations. -/
theorem reduce_append {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (h : Reduce s f es s' f' es')
    (rest : List AdministrativeInstruction) :
    Reduce s f (es ++ rest) s' f' (es' ++ rest) := by
  exact Reduce.label es es' 0 (.base [] rest) h
    (by simp [lfilled, lfill, constList]) (by simp [lfilled, lfill, constList])

/-- Lift an actual machine step through a constant stack prefix and continuation. -/
theorem reduce_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (h : Reduce s f es s' f' es')
    (pre rest : List AdministrativeInstruction) (hp : constList pre = true) :
    Reduce s f (pre ++ es ++ rest) s' f' (pre ++ es' ++ rest) := by
  exact Reduce.label es es' 0 (.base pre rest) h
    (by simp [lfilled, lfill, hp]) (by simp [lfilled, lfill, hp])

/-- Lift a finite real execution through its unchanged instruction continuation. -/
theorem reduceTrans_append {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction}
    (h : ReduceTrans (s,f,es) (s',f',es')) (rest : List AdministrativeInstruction) :
    ReduceTrans (s,f,es ++ rest) (s',f',es' ++ rest) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v →
      ReduceTrans (u.1,u.2.1,u.2.2 ++ rest) (v.1,v.2.1,v.2.2 ++ rest) := by
    intro u v hv
    induction hv with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      rcases b with ⟨sb,fb,eb⟩
      rcases c with ⟨sc,fc,ec⟩
      exact .tail ih (reduce_append hbc rest)
  exact lift h

/-- Original local-read/store fragment, before replacing locals with constants. -/
def localStore (addressLocal valueLocal off : Nat) : List AdministrativeInstruction :=
  [.basic (.getLocal addressLocal), .basic (.getLocal valueLocal),
   .basic (.store .i32 none ⟨0,2,off⟩)]

theorem local_store_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (a w : I32) (addressLocal valueLocal off : Nat)
    (ha : f.locs[addressLocal]? = some (.int32 a))
    (hw : f.locs[valueLocal]? = some (.int32 w))
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (h : a.toNat+off+4 ≤ lengthMem m) :
    ReduceTrans (s,f,localStore addressLocal valueLocal off)
      (updSMem s (updateListAt s.mems 0 (wordMemory m (a.toNat+off) w)),f,[]) := by
  let storeI : AdministrativeInstruction := .basic (.store .i32 none ⟨0,2,off⟩)
  have h1 : ReduceTuple (s,f,localStore addressLocal valueLocal off)
      (s,f,[const32 a,.basic (.getLocal valueLocal),storeI]) := by
    simpa [ReduceTuple, localStore, storeI, const32] using
      reduce_append (Reduce.getLocal ha) [.basic (.getLocal valueLocal),storeI]
  have h2 : ReduceTuple (s,f,[const32 a,.basic (.getLocal valueLocal),storeI])
      (s,f,[const32 a,const32 w,storeI]) := by
    simpa [ReduceTuple, storeI, const32] using
      reduce_context (Reduce.getLocal hw) [const32 a] [storeI]
        (by simp [constList, isConst, const32])
  have h3 : ReduceTuple (s,f,[const32 a,const32 w,storeI])
      (updSMem s (updateListAt s.mems 0 (wordMemory m (a.toNat+off) w)),f,[]) :=
    store_word_step_offset s f m a w off hf hm h
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- The two stores only; allocation's arithmetic, guards and global count remain separate duties. -/
def cellStores (a : Nat) (p q : Ptr) : List AdministrativeInstruction :=
  [const32 (BitVec.ofNat 32 (cellAddress a)), const32 (runtimeWord p),
   .basic (.store .i32 none ⟨0,2,0⟩),
   const32 (BitVec.ofNat 32 (cellAddress a)), const32 (runtimeWord q),
   .basic (.store .i32 none ⟨0,2,4⟩)]

/-- Composes both actual machine stores into one legal ordered execution. -/
theorem cell_store_execution (s : StoreRecord) (f : Frame) (m : Memory) (a : Nat) (p q : Ptr)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (fits : cellAddress a < 4294967296) (h : cellAddress a+8 ≤ lengthMem m) :
    ReduceTrans (s,f,cellStores a p q)
      (updSMem s (updateListAt s.mems 0 (cellMemory m a p q)), f, []) := by
  let m1 := wordMemory m (cellAddress a) (runtimeWord p)
  let s1 := updSMem s (updateListAt s.mems 0 m1)
  let rest : List AdministrativeInstruction :=
    [const32 (BitVec.ofNat 32 (cellAddress a)), const32 (runtimeWord q),
      .basic (.store .i32 none ⟨0,2,4⟩)]
  have hfirst : cellAddress a+4 ≤ lengthMem m := by omega
  have first : Reduce s f (cellStores a p q) s1 f rest := by
    simpa only [cellStores, s1, m1, rest, List.cons_append, List.nil_append] using
      reduce_append (cell_store_car s f m a p hf hm fits hfirst) rest
  have lookup : s1.mems[0]? = some m1 := by simp [s1, updSMem, updateListAt]
  have second : Reduce s1 f rest
      (updSMem s1 (updateListAt s1.mems 0 (cellMemory m a p q))) f [] := by
    have h1 : cellAddress a+8 ≤ lengthMem m1 := by
      dsimp only [m1]; rw [wordMemory_length _ _ _ hfirst]; exact h
    exact cell_store_cdr s1 f m1 a q hf lookup fits h1
  have final : updSMem s1 (updateListAt s1.mems 0 (cellMemory m a p q)) =
      updSMem s (updateListAt s.mems 0 (cellMemory m a p q)) := by
    simp [s1, updSMem, updateListAt]
  rw [final] at second
  have firstT : ReduceTuple (s,f,cellStores a p q) (s1,f,rest) := first
  have secondT : ReduceTuple (s1,f,rest)
      (updSMem s (updateListAt s.mems 0 (cellMemory m a p q)),f,[]) := second
  exact .tail (.tail .refl firstT) secondT

/-- The six local-read/store instructions used by alloc, in their original order. -/
def localCellStores : List AdministrativeInstruction := localStore 3 0 0 ++ localStore 3 1 4

/-- Actual local reads and both writes establish the cell's finite memory representation. -/
theorem local_cell_store_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (a : Nat) (p q : Ptr)
    (ha : f.locs[3]? = some (.int32 (BitVec.ofNat 32 (cellAddress a))))
    (hp : f.locs[0]? = some (.int32 (runtimeWord p)))
    (hq : f.locs[1]? = some (.int32 (runtimeWord q)))
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (fits : cellAddress a < 4294967296) (h : cellAddress a+8 ≤ lengthMem m) :
    ReduceTrans (s,f,localCellStores)
      (updSMem s (updateListAt s.mems 0 (cellMemory m a p q)),f,[]) := by
  let addr := BitVec.ofNat 32 (cellAddress a)
  have haddr : addr.toNat = cellAddress a := Nat.mod_eq_of_lt fits
  have hfirst : cellAddress a+4 ≤ lengthMem m := by omega
  let m1 := wordMemory m (cellAddress a) (runtimeWord p)
  let s1 := updSMem s (updateListAt s.mems 0 m1)
  have first : ReduceTrans (s,f,localStore 3 0 0) (s1,f,[]) := by
    simpa only [Nat.add_zero, haddr, s1, m1] using
      local_store_execution s f m addr (runtimeWord p) 3 0 0 ha hp hf hm
        (by simpa only [Nat.add_zero, haddr] using hfirst)
  have lookup : s1.mems[0]? = some m1 := by simp [s1, updSMem, updateListAt]
  have h1 : cellAddress a+8 ≤ lengthMem m1 := by
    dsimp only [m1]; rw [wordMemory_length _ _ _ hfirst]; exact h
  have second : ReduceTrans (s1,f,localStore 3 1 4)
      (updSMem s1 (updateListAt s1.mems 0 (cellMemory m a p q)),f,[]) := by
    simpa only [haddr, cellMemory, m1] using
      local_store_execution s1 f m1 addr (runtimeWord q) 3 1 4 ha hq hf lookup
        (by simpa only [haddr] using h1)
  have final : updSMem s1 (updateListAt s1.mems 0 (cellMemory m a p q)) =
      updSMem s (updateListAt s.mems 0 (cellMemory m a p q)) := by
    simp [s1, updSMem, updateListAt]
  rw [final] at second
  have first' : ReduceTrans (s,f,localCellStores) (s1,f,localStore 3 1 4) := by
    simpa only [localCellStores, List.nil_append] using
      reduceTrans_append first (localStore 3 1 4)
  exact first'.trans second

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.reduce_append
#print axioms SectorLisp.WasmBridge.cell_store_execution

#print axioms SectorLisp.WasmBridge.reduce_context
#print axioms SectorLisp.WasmBridge.reduceTrans_append
#print axioms SectorLisp.WasmBridge.local_store_execution

#print axioms SectorLisp.WasmBridge.local_cell_store_execution
