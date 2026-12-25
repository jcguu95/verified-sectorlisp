import SectorLispWasm.AllocFull
import SectorLispWasm.AbortCore

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Concrete guard-only bindings for alloc. No memory resource, successful
allocation, callee execution or future failure state is supplied. -/
structure AllocFailureContext (s : StoreRecord) (inst : Instance) (next : Nat) where
  countIndex : Nat
  limitIndex : Nat
  fuelIndex : Nat
  stepsIndex : Nat
  tickAddress : Nat
  requireAddress : Nat
  abortAddress : Nat
  countGlobal : Global
  limitGlobal : Global
  fuelGlobal : Global
  stepsGlobal : Global
  limit : I32
  fuel : I32
  steps : I32
  countBinding : inst.globs[1]?=some countIndex
  limitBinding : inst.globs[5]?=some limitIndex
  fuelBinding : inst.globs[3]?=some fuelIndex
  stepsBinding : inst.globs[4]?=some stepsIndex
  countLookup : s.globals[countIndex]?=some countGlobal
  limitLookup : s.globals[limitIndex]?=some limitGlobal
  fuelLookup : s.globals[fuelIndex]?=some fuelGlobal
  stepsLookup : s.globals[stepsIndex]?=some stepsGlobal
  countValue : countGlobal.val=.int32 (BitVec.ofNat 32 next)
  limitValue : limitGlobal.val=.int32 limit
  fuelValue : fuelGlobal.val=.int32 fuel
  stepsValue : stepsGlobal.val=.int32 steps
  fuelSteps : fuelIndex≠stepsIndex
  fuelCount : fuelIndex≠countIndex
  stepsCount : stepsIndex≠countIndex
  fuelLimit : fuelIndex≠limitIndex
  stepsLimit : stepsIndex≠limitIndex
  nonzero : fuel≠0
  nextFits : next<4294967296
  full : limit.toNat≤next
  tickBinding : inst.funcs[6]?=some tickAddress
  tickClosure : s.funcs[tickAddress]?=some (.funcNative inst (.tf [] []) [] GuardBody.tickBody)
  requireBinding : inst.funcs[5]?=some requireAddress
  requireClosure : s.funcs[requireAddress]?=some
    (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  abortBinding : inst.funcs[4]?=some abortAddress
  abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))

def AllocFailureContext.ticked {s : StoreRecord} {inst : Instance} {next : Nat}
    (h : AllocFailureContext s inst next) : StoreRecord :=
  tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps

/-- Full capacity guard reaches abort4 with code2/detail0 from the actual saved count and
limit global, before any address, memory.grow, new-cell stores or count update. -/
theorem alloc_limit_failure_abort (s : StoreRecord) (f : Frame) (next : Nat) (limit : I32)
    (limitIndex requireAddress abortAddress : Nat) (limitGlobal : Global)
    (saved : f.locs[2]?=some (.int32 (BitVec.ofNat 32 next)))
    (binding : f.inst.globs[5]?=some limitIndex)
    (found : s.globals[limitIndex]?=some limitGlobal) (value : limitGlobal.val=.int32 limit)
    (fits : next<4294967296) (full : limit.toNat≤next)
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f allocLimitCheck 2 0 := by
  let idx := BitVec.ofNat 32 next
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let suffix := [const32 2,const32 0,.basic (.call 5)]
  have h1 : ReduceTuple (s,f,allocLimitCheck)
      (s,f,[const32 idx,.basic (.getGlobal 5),cmp]++suffix) := by
    rw [alloc_limit_check_exact]
    simpa only [ReduceTuple,idx,cmp,suffix,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) ([.basic (.getGlobal 5),cmp]++suffix)
  have h2 : ReduceTuple (s,f,[const32 idx,.basic (.getGlobal 5),cmp]++suffix)
      (s,f,[const32 idx,const32 limit,cmp]++suffix) := by
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append,List.append_assoc] using
      reduce_context (global_read_step s f 5 limitIndex limitGlobal binding found)
        [const32 idx] ([cmp]++suffix) rfl
  have comparison : appRelop (.i (.lt .u)) (.int32 idx) (.int32 limit)=false := by
    change decide (idx.toNat<limit.toNat)=false
    have word : idx.toNat=next := Nat.mod_eq_of_lt fits
    simp [word,show ¬next<limit.toNat by omega]
  have h3 : ReduceTuple (s,f,[const32 idx,const32 limit,cmp]++suffix)
      (s,f,[const32 0]++suffix) := by
    simpa [ReduceTuple,cmp,comparison,wasmBool,const32] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 idx) (v2 := .int32 limit)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)) suffix
  have before : ReduceTrans (s,f,allocLimitCheck) (s,f,[const32 0]++suffix) :=
    .tail (.tail (.tail .refl h1) h2) h3
  obtain ⟨out,hole,path,pending⟩ := require_zero_abort_path s f f.inst 2 0 requireAddress abortAddress
    requireBinding requireClosure abortBinding abortClosure
  exact ⟨out,hole,before.trans path,pending⟩

/-- Complete alloc body executes its real tick and saved-count assignment before
capacity abort. Fuel/steps change exactly once; memory and heap count do not. -/
theorem alloc_body_capacity_abort (s : StoreRecord) (f : Frame) (next : Nat)
    (h : AllocFailureContext s f.inst next) (locals : 2<f.locs.length) :
    ∃ out hole, ReduceTrans (s,f,toEList AllocBody.body)
      (h.ticked,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 next)),out) ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
        [.int32 2,.int32 0] hole) := by
  let s1 := h.ticked
  let f1 := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 next))
  have tick : ReduceTrans (s,f,[.basic (.call 6)]) (s1,f,[]) :=
    tick_call_execution s f f.inst h.tickAddress h.fuelIndex h.stepsIndex h.requireAddress
      h.fuelGlobal h.stepsGlobal h.fuel h.steps h.tickBinding h.tickClosure h.fuelBinding h.stepsBinding
      h.fuelLookup h.stepsLookup h.fuelValue h.stepsValue h.fuelSteps h.nonzero h.requireBinding h.requireClosure
  have count : s1.globals[h.countIndex]?=some h.countGlobal := by
    dsimp only [s1,AllocFailureContext.ticked,tickStore]
    rw [global_write_other _ h.stepsIndex h.countIndex _ _ h.stepsCount,
      global_write_other _ h.fuelIndex h.countIndex _ _ h.fuelCount]
    exact h.countLookup
  have limit : s1.globals[h.limitIndex]?=some h.limitGlobal := by
    dsimp only [s1,AllocFailureContext.ticked,tickStore]
    rw [global_write_other _ h.stepsIndex h.limitIndex _ _ h.stepsLimit,
      global_write_other _ h.fuelIndex h.limitIndex _ _ h.fuelLimit]
    exact h.limitLookup
  have save := alloc_save_count_execution s1 f next h.countIndex h.countGlobal
    h.countBinding count h.countValue locals
  have saved : f1.locs[2]?=some (.int32 (BitVec.ofNat 32 next)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self locals
  have funcs : s1.funcs=s.funcs := rfl
  have require : s1.funcs[h.requireAddress]?=some
      (.funcNative f1.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody) := by
    rw [funcs];exact h.requireClosure
  have abort : s1.funcs[h.abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)) := by
    rw [funcs];exact h.abortClosure
  let suffix := allocAddressFragment++allocEnsureFragment++allocTail
  obtain ⟨out,hole,path,pending⟩ := (alloc_limit_failure_abort s1 f1 next h.limit h.limitIndex
    h.requireAddress h.abortAddress h.limitGlobal saved h.limitBinding limit h.limitValue
    h.nextFits h.full h.requireBinding require h.abortBinding abort).append suffix
  have tick' : ReduceTrans (s,f,[.basic (.call 6)]++allocSaveCount++allocLimitCheck++suffix)
      (s1,f,allocSaveCount++allocLimitCheck++suffix) := by
    simpa only [List.append_assoc,List.nil_append] using
      reduceTrans_append tick (allocSaveCount++allocLimitCheck++suffix)
  have save' : ReduceTrans (s1,f,allocSaveCount++allocLimitCheck++suffix)
      (s1,f1,allocLimitCheck++suffix) := by
    simpa only [List.append_assoc,List.nil_append] using reduceTrans_append save (allocLimitCheck++suffix)
  refine ⟨out,hole,?_,pending⟩
  rw [alloc_body_exact]
  simpa only [ReduceTrans,suffix,List.append_assoc,s1,f1] using (tick'.trans save').trans path

/-- Actual native alloc12 call reaches capacity abort after one real tick.
Arguments are arbitrary raw words; no successful allocation/run/certificate is
an input. The pending context keeps the saved count and the original caller. -/
theorem alloc_call_capacity_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (next address : Nat) (car cdr : I32) (h : AllocFailureContext s inst next)
    (binding : caller.inst.funcs[12]?=some address)
    (closure : s.funcs[address]?=some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,caller,[const32 car,const32 cdr,.basic (.call 12)],world⟩
      ⟨h.ticked,caller,out,world⟩ ∧ ∀ later final, BrowserRun b later ⟨h.ticked,caller,out,world⟩ final →
        later=[] ∧ final=⟨h.ticked,caller,out,world⟩ := by
  let entry : Frame := ⟨[.int32 car,.int32 cdr]++nZeros [.i32,.i32],inst⟩
  let finished := setLocalFrame entry 2 (.int32 (BitVec.ofNat 32 next))
  obtain ⟨out,hole,path,pending⟩ := alloc_body_capacity_abort s entry next h (by simp [entry,nZeros])
  have call : ReduceTuple (s,caller,[const32 car,const32 cdr,.basic (.call 12)])
      (s,caller,[const32 car,const32 cdr,.invoke address]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call binding) [const32 car,const32 cdr] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 car,const32 cdr,.invoke address])
      (s,caller,[.local 1 entry [.label 1 [] (toEList AllocBody.body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body)
      [.i32,.i32] [.i32,.i32] [.int32 car,.int32 cdr] 2 2 (nZeros [.i32,.i32]) inst
      closure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let finalCode : List AdministrativeInstruction := [.local 1 finished [.label 1 [] out]]
  let finalHole : Llholed := .local [] 1 finished (.label [] 1 [] hole []) []
  have before : ReduceTrans (s,caller,[const32 car,const32 cdr,.basic (.call 12)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList AllocBody.body)]]) := .tail (.tail .refl call) invoke
  have whole : ReduceTrans (s,caller,[const32 car,const32 cdr,.basic (.call 12)])
      (h.ticked,caller,finalCode) := before.trans (reduceTrans_native_context path caller 1)
  have finalValue : toVal finalCode=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 2,.int32 0] finalHole) := by
    have source : out=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 2,.int32 0]] := (of_to_val _ _ pending).symm
    dsimp only [finalCode,finalHole]
    rw [source]
    exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 2,.int32 0]
      (.local [] 1 finished (.label [] 1 [] hole []) []))
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans whole b world
  exact ⟨actions,finalCode,run,fun later final run => browser_abort_terminal b h.ticked caller world
    finalCode 2 0 finalHole finalValue run⟩

/-- Capacity failure has exactly one fuel/step update, unchanged count/limit,
and unchanged entire memory/function/table components. -/
theorem AllocFailureContext.ticked_observations {s : StoreRecord} {inst : Instance} {next : Nat}
    (h : AllocFailureContext s inst next) :
    h.ticked.globals[h.fuelIndex]?=some {h.fuelGlobal with val := .int32 (h.fuel-1)} ∧
    h.ticked.globals[h.stepsIndex]?=some {h.stepsGlobal with val := .int32 (h.steps+1)} ∧
    h.ticked.globals[h.countIndex]?=some h.countGlobal ∧
    h.ticked.globals[h.limitIndex]?=some h.limitGlobal ∧
    h.ticked.mems=s.mems ∧ h.ticked.funcs=s.funcs ∧ h.ticked.tables=s.tables := by
  have obs := tickStore_observations s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
    h.fuelLookup h.stepsLookup h.fuelSteps
  refine ⟨obs.1,obs.2.1,?_,?_,obs.2.2.1,obs.2.2.2.1,obs.2.2.2.2⟩
  · dsimp only [AllocFailureContext.ticked,tickStore]
    rw [global_write_other _ h.stepsIndex h.countIndex _ _ h.stepsCount,
      global_write_other _ h.fuelIndex h.countIndex _ _ h.fuelCount]
    exact h.countLookup
  · dsimp only [AllocFailureContext.ticked,tickStore]
    rw [global_write_other _ h.stepsIndex h.limitIndex _ _ h.stepsLimit,
      global_write_other _ h.fuelIndex h.limitIndex _ _ h.fuelLimit]
    exact h.limitLookup

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_limit_failure_abort
#print axioms SectorLisp.WasmBridge.alloc_body_capacity_abort
#print axioms SectorLisp.WasmBridge.alloc_call_capacity_terminal
#print axioms SectorLisp.WasmBridge.AllocFailureContext.ticked_observations
