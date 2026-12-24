import SectorLispWasm.AllocGuard
import SectorLispWasm.AllocEnsure
import SectorLispWasm.AllocTail
import SectorLispWasm.Tick

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Concrete bindings, lookups and resources for alloc. No callee correctness is assumed. -/
structure AllocContext (s : StoreRecord) (inst : Instance) (m : Memory) (next : Nat) where
  countIndex : Nat
  limitIndex : Nat
  fuelIndex : Nat
  stepsIndex : Nat
  tickAddress : Nat
  ensureAddress : Nat
  requireAddress : Nat
  old : Nat
  countGlobal : Global
  limitGlobal : Global
  fuelGlobal : Global
  stepsGlobal : Global
  limit : I32
  fuel : I32
  steps : I32
  countBinding : inst.globs[1]? = some countIndex
  limitBinding : inst.globs[5]? = some limitIndex
  fuelBinding : inst.globs[3]? = some fuelIndex
  stepsBinding : inst.globs[4]? = some stepsIndex
  countLookup : s.globals[countIndex]? = some countGlobal
  limitLookup : s.globals[limitIndex]? = some limitGlobal
  fuelLookup : s.globals[fuelIndex]? = some fuelGlobal
  stepsLookup : s.globals[stepsIndex]? = some stepsGlobal
  countValue : countGlobal.val = .int32 (BitVec.ofNat 32 next)
  limitValue : limitGlobal.val = .int32 limit
  fuelValue : fuelGlobal.val = .int32 fuel
  stepsValue : stepsGlobal.val = .int32 steps
  fuelSteps : fuelIndex ≠ stepsIndex
  fuelCount : fuelIndex ≠ countIndex
  stepsCount : stepsIndex ≠ countIndex
  fuelLimit : fuelIndex ≠ limitIndex
  stepsLimit : stepsIndex ≠ limitIndex
  fuelNonzero : fuel ≠ 0
  room : next < limit.toNat
  tickBinding : inst.funcs[6]? = some tickAddress
  tickClosure : s.funcs[tickAddress]? = some (.funcNative inst (.tf [] []) [] GuardBody.tickBody)
  ensureBinding : inst.funcs[7]? = some ensureAddress
  ensureClosure : s.funcs[ensureAddress]? = some
    (.funcNative inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body)
  requireBinding : inst.funcs[5]? = some requireAddress
  requireClosure : s.funcs[requireAddress]? = some
    (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  memoryBinding : inst.memory[0]? = some 0
  memoryLookup : s.mems[0]? = some m
  wholePages : lengthMem m = old*pageSize
  address : m.type.address = .i32
  oldFits : old < 65536
  endBound : cellAddress next+8+65535 < 4294967296
  capacity : max old (ceilingPages (cellAddress next+8)) ≤ m.type.address.pageLimit
  maximum : m.type.limits.max.all (max old (ceilingPages (cellAddress next+8)) ≤ ·) = true

def allocFrame (f : Frame) (next : Nat) : Frame :=
  setLocalFrame (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 next))) 3
    (.int32 (BitVec.ofNat 32 (cellAddress next)))

def fullAllocStore {inst : Instance} (s : StoreRecord) (m : Memory) (next : Nat)
    (h : AllocContext s inst m next) (p q : Ptr) : StoreRecord :=
  let ticked := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  allocatedStore (ensureStore ticked m (allocEnd next)) (ensuredMemory m (allocEnd next))
    next h.countIndex h.countGlobal p q

/-- Split the exact decoded body, retaining every original instruction in order. -/
theorem alloc_body_exact : toEList AllocBody.body =
    [.basic (.call 6)] ++ allocSaveCount ++ allocLimitCheck ++ allocAddressFragment ++
      allocEnsureFragment ++ allocTail := by decide +kernel

/-- Full original alloc body: tick, count/limit, address, ensure, stores/count and result.
The saved-local and memory-bound duties of the former suffix contract are discharged here. -/
theorem alloc_body_execution (s : StoreRecord) (f : Frame) (m : Memory) (heap : Heap)
    (next : Nat) (p q : Ptr) (h : AllocContext s f.inst m next)
    (stored : HeapStored heap next (memoryView m.data))
    (hp : f.locs[0]? = some (.int32 (runtimeWord p)))
    (hq : f.locs[1]? = some (.int32 (runtimeWord q))) (locals : 3 < f.locs.length) :
    ReduceTrans (s,f,toEList AllocBody.body)
      (fullAllocStore s m next h p q,allocFrame f next,[const32 (runtimeWord (.cell next))]) ∧
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next p q).data) := by
  let s1 := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  let f1 := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 next))
  let f2 := allocFrame f next
  let s2 := ensureStore s1 m (allocEnd next)
  let m2 := ensuredMemory m (allocEnd next)
  have tick : ReduceTrans (s,f,[.basic (.call 6)]) (s1,f,[]) :=
    tick_call_execution s f f.inst h.tickAddress h.fuelIndex h.stepsIndex h.requireAddress
      h.fuelGlobal h.stepsGlobal h.fuel h.steps h.tickBinding h.tickClosure
      h.fuelBinding h.stepsBinding h.fuelLookup h.stepsLookup h.fuelValue h.stepsValue
      h.fuelSteps h.fuelNonzero h.requireBinding h.requireClosure
  have countLookup1 : s1.globals[h.countIndex]? = some h.countGlobal := by
    dsimp only [s1,tickStore]
    rw [global_write_other _ h.stepsIndex h.countIndex _ _ h.stepsCount,
      global_write_other _ h.fuelIndex h.countIndex _ _ h.fuelCount]
    exact h.countLookup
  have limitLookup1 : s1.globals[h.limitIndex]? = some h.limitGlobal := by
    dsimp only [s1,tickStore]
    rw [global_write_other _ h.stepsIndex h.limitIndex _ _ h.stepsLimit,
      global_write_other _ h.fuelIndex h.limitIndex _ _ h.fuelLimit]
    exact h.limitLookup
  have save : ReduceTrans (s1,f,allocSaveCount) (s1,f1,[]) :=
    alloc_save_count_execution s1 f next h.countIndex h.countGlobal h.countBinding countLookup1
      h.countValue (by omega)
  have localIndex1 : f1.locs[2]? = some (.int32 (BitVec.ofNat 32 next)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self (by omega : 2 < f.locs.length)
  have locals1 : 3 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have nextFits : next < 4294967296 := by
    have bound := h.endBound
    simp only [cellAddress] at bound
    omega
  have limit : ReduceTrans (s1,f1,allocLimitCheck) (s1,f1,[]) :=
    alloc_limit_check_execution s1 f1 next h.limit h.limitIndex h.requireAddress h.limitGlobal
      localIndex1 h.limitBinding limitLookup1 h.limitValue nextFits h.room h.requireBinding h.requireClosure
  have addressExec : ReduceTrans (s1,f1,allocAddressFragment) (s1,f2,[]) :=
    alloc_address_execution s1 f1 next localIndex1 locals1
  have addressLocal : f2.locs[3]? = some (.int32 (BitVec.ofNat 32 (cellAddress next))) :=
    alloc_address_local f1 next locals1
  have ensure : ReduceTrans (s1,f2,allocEnsureFragment) (s2,f2,[]) :=
    alloc_ensure_execution s1 f2 m next h.old h.ensureAddress h.requireAddress addressLocal
      h.ensureBinding h.ensureClosure h.memoryBinding h.memoryLookup h.wholePages h.address h.oldFits
      h.endBound h.capacity h.maximum h.requireBinding h.requireClosure
  have localIndex2 : f2.locs[2]? = some (.int32 (BitVec.ofNat 32 next)) := by
    simpa only [f2,allocFrame,setLocalFrame_other _ 3 2 _ (by decide)] using localIndex1
  have hp2 : f2.locs[0]? = some (.int32 (runtimeWord p)) := by
    simpa only [f2,allocFrame,setLocalFrame_other _ 3 0 _ (by decide),
      setLocalFrame_other _ 2 0 _ (by decide)] using hp
  have hq2 : f2.locs[1]? = some (.int32 (runtimeWord q)) := by
    simpa only [f2,allocFrame,setLocalFrame_other _ 3 1 _ (by decide),
      setLocalFrame_other _ 2 1 _ (by decide)] using hq
  have countLookup2 : s2.globals[h.countIndex]? = some h.countGlobal := by
    rw [show s2.globals = s1.globals from (ensureStore_fields s1 m (allocEnd next)).2.2]
    exact countLookup1
  have memoryLookup2 : s2.mems[0]? = some m2 := ensureStore_lookup s1 m (allocEnd next) h.memoryLookup
  obtain ⟨memoryBound,stored2⟩ := alloc_ensure_memory m next h.old heap h.wholePages (by have := h.endBound; omega) stored
  obtain ⟨tailExec,representation⟩ := alloc_tail_correct s2 f2 m2 heap next h.countIndex h.countGlobal p q
    stored2 localIndex2 addressLocal hp2 hq2 h.memoryBinding memoryLookup2 h.countBinding countLookup2
    (by have := h.endBound; omega) memoryBound
  have tick' : ReduceTrans
      (s,f,[.basic (.call 6)] ++ allocSaveCount ++ allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail)
      (s1,f,allocSaveCount ++ allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail) := by
    simpa only [List.append_assoc,List.nil_append] using
      reduceTrans_append tick (allocSaveCount ++ allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail)
  have save' : ReduceTrans (s1,f,allocSaveCount ++ allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail)
      (s1,f1,allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail) := by
    simpa only [List.append_assoc,List.nil_append] using
      reduceTrans_append save (allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail)
  have limit' : ReduceTrans (s1,f1,allocLimitCheck ++ allocAddressFragment ++ allocEnsureFragment ++ allocTail)
      (s1,f1,allocAddressFragment ++ allocEnsureFragment ++ allocTail) := by
    simpa only [List.append_assoc,List.nil_append] using
      reduceTrans_append limit (allocAddressFragment ++ allocEnsureFragment ++ allocTail)
  have address' : ReduceTrans (s1,f1,allocAddressFragment ++ allocEnsureFragment ++ allocTail)
      (s1,f2,allocEnsureFragment ++ allocTail) := by
    simpa only [List.append_assoc,List.nil_append] using reduceTrans_append addressExec (allocEnsureFragment ++ allocTail)
  have ensure' : ReduceTrans (s1,f2,allocEnsureFragment ++ allocTail) (s2,f2,allocTail) := by
    simpa only [List.nil_append] using reduceTrans_append ensure allocTail
  refine ⟨?_,representation⟩
  rw [alloc_body_exact]
  exact ((((tick'.trans save').trans limit').trans address').trans ensure').trans tailExec

/-- Complete original native allocation call, with initial locals and caller return. -/
theorem alloc_call_execution (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (heap : Heap) (next allocAddress : Nat) (p q : Ptr)
    (h : AllocContext s inst m next)
    (binding : caller.inst.funcs[12]? = some allocAddress)
    (closure : s.funcs[allocAddress]? = some
      (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body))
    (stored : HeapStored heap next (memoryView m.data)) :
    ReduceTrans (s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)])
      (fullAllocStore s m next h p q,caller,[const32 (runtimeWord (.cell next))]) ∧
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next p q).data) := by
  let frame : Frame := {locs := [.int32 (runtimeWord p),.int32 (runtimeWord q),.int32 0,.int32 0],inst := inst}
  obtain ⟨exec,representation⟩ := alloc_body_execution s frame m heap next p q h stored
    (by simp [frame]) (by simp [frame]) (by simp [frame])
  refine ⟨?_,representation⟩
  simpa [frame,nZeros,bitzero,vToEList,const32] using
    call_native_execution s (fullAllocStore s m next h p q) caller (allocFrame frame next) inst
      12 allocAddress [.i32,.i32] [.i32] [.i32,.i32] AllocBody.body
      [.int32 (runtimeWord p),.int32 (runtimeWord q)] [.int32 (runtimeWord (.cell next))]
      binding closure rfl rfl exec

/-- The final allocation store has exact count/fuel/steps and preserves closures/tables. -/
theorem fullAllocStore_observations (s : StoreRecord) (inst : Instance) (m : Memory) (next : Nat)
    (h : AllocContext s inst m next) (p q : Ptr) :
    (fullAllocStore s m next h p q).globals[h.countIndex]? =
      some {h.countGlobal with val := .int32 (BitVec.ofNat 32 (next+1))} ∧
    (fullAllocStore s m next h p q).globals[h.fuelIndex]? =
      some {h.fuelGlobal with val := .int32 (h.fuel-1)} ∧
    (fullAllocStore s m next h p q).globals[h.stepsIndex]? =
      some {h.stepsGlobal with val := .int32 (h.steps+1)} ∧
    (fullAllocStore s m next h p q).funcs = s.funcs ∧
    (fullAllocStore s m next h p q).tables = s.tables ∧
    (fullAllocStore s m next h p q).mems[0]? =
      some (cellMemory (ensuredMemory m (allocEnd next)) next p q) := by
  let s1 := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  let s2 := ensureStore s1 m (allocEnd next)
  have globals2 : s2.globals = s1.globals := (ensureStore_fields s1 m (allocEnd next)).2.2
  have countLookup1 : s1.globals[h.countIndex]? = some h.countGlobal := by
    dsimp only [s1,tickStore]
    rw [global_write_other _ h.stepsIndex h.countIndex _ _ h.stepsCount,
      global_write_other _ h.fuelIndex h.countIndex _ _ h.fuelCount]
    exact h.countLookup
  obtain ⟨fuel,steps,_,_,_⟩ := tickStore_observations s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal
    h.fuel h.steps h.fuelLookup h.stepsLookup h.fuelSteps
  have countLookup2 : s2.globals[h.countIndex]? = some h.countGlobal := by rw [globals2]; exact countLookup1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact global_write_lookup _ h.countIndex h.countGlobal (.int32 (BitVec.ofNat 32 (next+1))) countLookup2
  · change (writeGlobal _ h.countIndex h.countGlobal _).globals[h.fuelIndex]? = _
    rw [global_write_other _ h.countIndex h.fuelIndex _ _ (Ne.symm h.fuelCount)]
    change s2.globals[h.fuelIndex]? = _
    rw [globals2]; exact fuel
  · change (writeGlobal _ h.countIndex h.countGlobal _).globals[h.stepsIndex]? = _
    rw [global_write_other _ h.countIndex h.stepsIndex _ _ (Ne.symm h.stepsCount)]
    change s2.globals[h.stepsIndex]? = _
    rw [globals2]; exact steps
  · exact (ensureStore_fields s1 m (allocEnd next)).1
  · exact (ensureStore_fields s1 m (allocEnd next)).2.1
  · simp [fullAllocStore,allocatedStore,writeGlobal,updSMem,updateListAt]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_body_exact
#print axioms SectorLisp.WasmBridge.alloc_body_execution

#print axioms SectorLisp.WasmBridge.alloc_call_execution
#print axioms SectorLisp.WasmBridge.fullAllocStore_observations
