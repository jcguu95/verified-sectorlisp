import SectorLispWasm.RequireGuardValue
import SectorLispWasm.UnsignedCountArithmetic

namespace SectorLisp.WasmBridge.AllocGuardCount
open Wasm IrisWasm JournalFrameOrigins

/-- At alloc's actual unsigned comparison, a SAME supplied parent continuation
to this caller's count-write source derives room and the nonwrapping successor.
The actual call5/require/abort contract supplies nonzero; neither a successful
future allocation nor an initial_count/heap_limit admission bound is assumed.
This does not yet identify a later add operand with the saved local2 index. -/
theorem comparison_count_bound (b : HostBindings) (store out : StoreRecord) (caller after : Frame)
 (world : HostWorld) (owner : Instance) (requireAddress abortAddress : Nat) (index limit : I32)
 (tail next : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (requireBinding : caller.inst.funcs[5]?=some requireAddress)
 (requireClosure : store.funcs[requireAddress]?=some
  (.funcNative owner (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
 (abortBinding : owner.funcs[4]?=some abortAddress)
 (abortClosure : store.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
 (comparison : Reduce store caller
  ([const32 index,const32 limit,.basic (.relop .i32 (.i (.lt .u)))]++
    [const32 2,const32 0,.basic (.call 5)]++tail) out after next)
 (run : JournalScopeHistory.ProjectedRun b records ⟨out,after,[.label 1 [] next],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 out=store ∧ after=caller ∧ index.toNat < limit.toNat ∧
  (index+1).toNat=index.toNat+1 ∧ index.toNat < (index+1).toNat := by
 obtain ⟨sameStore,sameFrame,result⟩ := UnsignedCountArithmetic.comparison_step store out caller after
  index limit ([const32 2,const32 0,.basic (.call 5)]++tail) next
  (by simpa only [List.append_assoc] using comparison)
 subst out
 subst after
 subst next
 have nonzero := RequireGuardValue.call_nonzero b store caller world owner requireAddress abortAddress
  (UnsignedCountArithmetic.guardWord index limit) 2 0 tail records current
  requireBinding requireClosure abortBinding abortClosure (by simpa [vToEList,const32] using run) owned
 have room := (UnsignedCountArithmetic.guard_nonzero_iff index limit).mp nonzero
 exact ⟨rfl,rfl,room,UnsignedCountArithmetic.increment_nowrap index limit room⟩

end SectorLisp.WasmBridge.AllocGuardCount
#print axioms SectorLisp.WasmBridge.AllocGuardCount.comparison_count_bound
