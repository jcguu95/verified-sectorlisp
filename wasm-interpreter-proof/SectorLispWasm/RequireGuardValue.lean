import SectorLispWasm.RequireZeroBarrier

namespace SectorLisp.WasmBridge.RequireGuardValue
open Wasm IrisWasm JournalFrameOrigins

/-- A typed actual require call in the SAME projected history leading to this
caller's count write has a nonzero guard argument. The actual zero branch is
excluded using abort4's precise browser contract, with no future-success or
initial-count premise. Closure and binding lookups are explicit at this phase. -/
theorem call_nonzero (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (requireAddress abortAddress : Nat) (ok code detail : I32)
 (tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (requireBinding : caller.inst.funcs[5]?=some requireAddress)
 (requireClosure : store.funcs[requireAddress]?=some
  (.funcNative owner (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
 (abortBinding : owner.funcs[4]?=some abortAddress)
 (abortClosure : store.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (vToEList [.int32 ok,.int32 code,.int32 detail]++ .basic (.call 5)::tail)],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) : ok≠0 := by
 intro zero
 subst ok
 obtain ⟨_,_,pre,returned,rest,out,childEnd,bodyEnd,endWorld,_,_,_,_,_,parentPrefix,_,
  exitActual,exitLocated,_,suffix⟩ := RequireCountReturn.call_return b store caller world owner requireAddress
   (.int32 0) (.int32 code) (.int32 detail) tail records current requireBinding requireClosure run owned
 have one : JournalScopeHistory.ProjectedRun b [returned]
  ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] tail],endWorld⟩ := .tail (.refl _) exitActual exitLocated
 have joined := ApplicationChildExit.append (ApplicationChildExit.append parentPrefix one) suffix
 exact RequireZeroBarrier.zero_no_write b store caller world owner abortAddress code detail tail
  ((pre++[returned])++rest) current abortBinding abortClosure joined owned

end SectorLisp.WasmBridge.RequireGuardValue
#print axioms SectorLisp.WasmBridge.RequireGuardValue.call_nonzero
