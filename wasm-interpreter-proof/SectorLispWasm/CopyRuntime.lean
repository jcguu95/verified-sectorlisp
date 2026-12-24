import SectorLispWasm.CopyStageAlloc
import SectorLisp.Resources

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Concrete single-module bindings and finite capacity, with no execution/callee-correctness field. -/
structure CopyRuntime where
  inst : Instance
  funcs : List FunctionClosure
  copyAddress : Nat
  tickAddress : Nat
  requireAddress : Nat
  ensureAddress : Nat
  allocAddress : Nat
  hitAddress : Nat
  countTemplate : Global
  fuelTemplate : Global
  stepsTemplate : Global
  limitGlobal : Global
  limit : Nat
  maxPages : Nat
  countBinding : inst.globs[1]? = some 1
  fuelBinding : inst.globs[3]? = some 3
  stepsBinding : inst.globs[4]? = some 4
  limitBinding : inst.globs[5]? = some 5
  copyBinding : inst.funcs[15]? = some copyAddress
  tickBinding : inst.funcs[6]? = some tickAddress
  requireBinding : inst.funcs[5]? = some requireAddress
  ensureBinding : inst.funcs[7]? = some ensureAddress
  allocBinding : inst.funcs[12]? = some allocAddress
  hitBinding : inst.funcs[3]? = some hitAddress
  memoryBinding : inst.memory[0]? = some 0
  copyClosure : funcs[copyAddress]? = some
    (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32] CopyBody.body)
  tickClosure : funcs[tickAddress]? = some (.funcNative inst (.tf [] []) [] GuardBody.tickBody)
  requireClosure : funcs[requireAddress]? = some
    (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  ensureClosure : funcs[ensureAddress]? = some
    (.funcNative inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body)
  allocClosure : funcs[allocAddress]? = some
    (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body)
  hitClosure : funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))
  limitValue : limitGlobal.val = .int32 (BitVec.ofNat 32 limit)
  limitFits : limit < 4294967296
  addressBound : cellAddress limit+8+65535 < 4294967296
  pageBound : ceilingPages (cellAddress limit+8) ≤ maxPages
  pagesFit : maxPages < 65536

/-- Actual machine counters, memory and source/scratch view needed at a recursive call.
Finite resources and concrete lookups are explicit; no recursive execution is assumed. -/
structure CopyRuntimeState (env : CopyRuntime) (src heap : Heap) (mark base next fuel : Nat)
    (steps : I32) (s : StoreRecord) (m : Memory) : Prop where
  funcs : s.funcs = env.funcs
  countLookup : s.globals[1]? = some {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)}
  fuelLookup : s.globals[3]? = some {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
  stepsLookup : s.globals[4]? = some {env.stepsTemplate with val := .int32 steps}
  limitLookup : s.globals[5]? = some env.limitGlobal
  fuelFits : fuel < 4294967296
  nextBound : next ≤ env.limit
  memory : s.mems[0]? = some m
  address : m.type.address = .i32
  pages : ∃ old, lengthMem m = old*pageSize ∧ old ≤ env.maxPages
  maximum : m.type.limits.max.all (env.maxPages ≤ ·) = true
  covers : cellAddress next ≤ lengthMem m
  stored : HeapStored (stagingHeap src heap mark base) next (memoryView m.data)
  fresh : FreshFrom heap next
  order : mark ≤ base
  lower : base ≤ next

/-- Successful source copier results inherit existing frontier/fresh bounds by uniqueness. -/
theorem source_copy_bounds (src heap : Heap) (mark next fuel : Nat) (p : Ptr) (v : Value)
    (r : CopyResult) (represented : Represents src p v) (fresh : FreshFrom heap next)
    (order : mark ≤ next) (depth : v.depth < fuel)
    (run : copy src mark fuel heap next p = some r) :
    next ≤ r.next ∧ r.next ≤ next+v.cells ∧ FreshFrom r.heap r.next := by
  obtain ⟨expected,copied,lower,upper,free⟩ := copy_complete represented fresh order depth
  have same : expected = r := Option.some.inj (copied.symm.trans run)
  subst expected
  exact ⟨lower,upper,free⟩

/-- Concrete state supplies all hypotheses of the actual tick proof. -/
def CopyRuntimeState.tickContext {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m) (positive : 0 < fuel) :
    CopyTickContext s env.inst where
  tickAddress := env.tickAddress
  requireAddress := env.requireAddress
  fuelIndex := 3
  stepsIndex := 4
  fuelGlobal := {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
  stepsGlobal := {env.stepsTemplate with val := .int32 steps}
  fuel := BitVec.ofNat 32 fuel
  steps := steps
  tickBinding := env.tickBinding
  tickClosure := by rw [state.funcs]; exact env.tickClosure
  requireBinding := env.requireBinding
  requireClosure := by rw [state.funcs]; exact env.requireClosure
  fuelBinding := env.fuelBinding
  stepsBinding := env.stepsBinding
  fuelLookup := state.fuelLookup
  stepsLookup := state.stepsLookup
  fuelValue := rfl
  stepsValue := rfl
  distinct := by decide
  nonzero := by
    intro zero
    have word : (BitVec.ofNat 32 fuel).toNat = fuel := Nat.mod_eq_of_lt state.fuelFits
    rw [zero] at word
    have : (0 : I32).toNat = 0 := rfl
    omega

/-- Concrete finite capacities supply all hypotheses of the full actual allocation proof. -/
noncomputable def CopyRuntimeState.allocContext {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (positive : 0 < fuel) (room : next < env.limit) : AllocContext s env.inst m next := by
  let old := Classical.choose state.pages
  have whole := (Classical.choose_spec state.pages).1
  have oldBound := (Classical.choose_spec state.pages).2
  have targetBound : ceilingPages (cellAddress next+8) ≤ env.maxPages := by
    have bound := env.pageBound
    unfold ceilingPages cellAddress at bound ⊢
    omega
  have maxBound : max old (ceilingPages (cellAddress next+8)) ≤ env.maxPages := by omega
  have capacity : max old (ceilingPages (cellAddress next+8)) ≤ m.type.address.pageLimit := by
    rw [state.address]
    change max old (ceilingPages (cellAddress next+8)) ≤ 65536
    have fit := env.pagesFit
    omega
  have maximum : m.type.limits.max.all (max old (ceilingPages (cellAddress next+8)) ≤ ·) = true := by
    have cap := state.maximum
    cases found : m.type.limits.max with
    | none => simp
    | some value => simp only [found,Option.all_some,decide_eq_true_eq] at cap ⊢; omega
  refine {
    countIndex := 1
    limitIndex := 5
    fuelIndex := 3
    stepsIndex := 4
    tickAddress := env.tickAddress
    ensureAddress := env.ensureAddress
    requireAddress := env.requireAddress
    old := old
    countGlobal := {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)}
    limitGlobal := env.limitGlobal
    fuelGlobal := {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
    stepsGlobal := {env.stepsTemplate with val := .int32 steps}
    limit := BitVec.ofNat 32 env.limit
    fuel := BitVec.ofNat 32 fuel
    steps := steps
    countBinding := env.countBinding
    limitBinding := env.limitBinding
    fuelBinding := env.fuelBinding
    stepsBinding := env.stepsBinding
    countLookup := state.countLookup
    limitLookup := state.limitLookup
    fuelLookup := state.fuelLookup
    stepsLookup := state.stepsLookup
    countValue := rfl
    limitValue := env.limitValue
    fuelValue := rfl
    stepsValue := rfl
    fuelSteps := (by decide)
    fuelCount := (by decide)
    stepsCount := (by decide)
    fuelLimit := (by decide)
    stepsLimit := (by decide)
    fuelNonzero := (state.tickContext positive).nonzero
    room := ?_
    tickBinding := env.tickBinding
    tickClosure := ?_
    ensureBinding := env.ensureBinding
    ensureClosure := ?_
    requireBinding := env.requireBinding
    requireClosure := ?_
    memoryBinding := env.memoryBinding
    memoryLookup := state.memory
    wholePages := whole
    address := state.address
    oldFits := ?_
    endBound := ?_
    capacity := capacity
    maximum := maximum }
  · simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt env.limitFits] using room
  · rw [state.funcs]; exact env.tickClosure
  · rw [state.funcs]; exact env.ensureClosure
  · rw [state.funcs]; exact env.requireClosure
  · have fit := env.pagesFit; omega
  · have bound := env.addressBound
    unfold cellAddress at bound ⊢
    omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.source_copy_bounds
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.tickContext
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.allocContext
