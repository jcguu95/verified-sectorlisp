import SectorLispWasm.RepairedInternEntry
import SectorLispWasm.InternDynamic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedIntern
open Wasm
/-- Complete existing-name lookup from actual call28, through both ordered searches.
All misses reach the exact new-name code; allocation/copy is not claimed here. -/
theorem intern_search_call (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch finish : Nat) (token : List X86.Byte)
    (builtins full : List (Nat × List X86.Byte)) (address : Nat) (cache frontier : Global)
    (context : InternContext s inst m scratch) (instanceEq : caller.inst = inst)
    (binding : inst.funcs[28]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternFallbackRepair.body))
    (cacheBinding : inst.globs[7]? = some 7) (cacheLookup : s.globals[7]? = some cache)
    (frontierBinding : inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (frontierValue : frontier.val = .int32 (BitVec.ofNat 32 finish)) (finishBound : finish≤32768)
    (builtinNames : InternNamesStored m 0 builtins) (count : builtins.length=12)
    (fullNames : InternDynamicStored m 0 finish full)
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ∃ actions finalFrame, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,
        internDynamicResultCode finalFrame (X86.firstInitialName token (builtins++full)),
        internDynamicResultWorld w (X86.firstInitialName token (builtins++full))⟩ ∧
      (X86.firstInitialName token (builtins++full)=none → InternBuiltinState finalFrame inst token 12 ∧
        finalFrame.locs[2]? = some (.int32 (BitVec.ofNat 32 finish))) := by
  let s1 := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  obtain ⟨builtinActions,builtinFrame,builtinRun,builtinPost⟩ := intern_builtin_call b s caller inst m w scratch token
    builtins address cache context instanceEq binding closure cacheBinding cacheLookup builtinNames count
    tokenStored tokenNonzero tokenBound tokenFits
  cases lookup : X86.firstInitialName token builtins with
  | some symbol =>
    refine ⟨builtinActions,builtinFrame,?_,?_⟩
    · simpa only [first_initial_name_append,lookup,internBuiltinResultCode,internBuiltinResultWorld,
        internDynamicResultCode,internDynamicResultWorld] using builtinRun
    · intro impossible; simp only [first_initial_name_append,lookup] at impossible; contradiction
  | none =>
    have state := builtinPost lookup
    have entry := InternFallbackRepair.repaired_dynamic_entry s1 caller builtinFrame state.locals
    obtain ⟨entryActions,entryRun,_⟩ := browser_run_of_reduceTrans entry b w
    let ready := setLocalFrame builtinFrame 2 (.int32 (BitVec.ofNat 32 0))
    have readyState : InternBuiltinState ready inst token 12 := state.afterOffset
    have readySaved : ready.locs[2]? = some (.int32 (BitVec.ofNat 32 0)) := by
      simpa only [ready,setLocalFrame] using List.getElem?_set_self state.locals
    have frontierRetained : s1.globals[2]? = some frontier := by
      rw [global_write_other _ 7 2 _ _ (by decide)]; exact frontierLookup
    obtain ⟨searchActions,finalFrame,search,post⟩ := intern_dynamic_correct b s1 caller ready inst m w scratch 0 finish
      token full frontier (context.afterCache cache (BitVec.ofNat 32 token.length)) readyState readySaved
      frontierBinding frontierRetained frontierValue finishBound fullNames tokenStored tokenNonzero tokenBound tokenFits
    have builtinRun' : BrowserRun b builtinActions
        ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
        ⟨s1,caller,[.local 1 builtinFrame [.label 1 [] (toEList InternFallbackRepair.suffix)]],w⟩ := by
      simpa only [lookup,internBuiltinResultCode,internBuiltinResultWorld,s1] using builtinRun
    have run := browser_run_trans (browser_run_trans builtinRun' entryRun) search
    refine ⟨(builtinActions ++ entryActions) ++ searchActions,finalFrame,?_,?_⟩
    · simpa only [first_initial_name_append,lookup,s1] using run
    · intro missing; apply post; simpa only [first_initial_name_append,lookup] using missing
end SectorLisp.WasmBridge.RepairedIntern
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_search_call
