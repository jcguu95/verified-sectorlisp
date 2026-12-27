import SectorLispWasm.RepairedInternSearch
import SectorLispWasm.InternCreationFailure
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedIntern
open Wasm IrisWasm
/-- Complete actual repaired call28 searches both name tables, then a genuine miss
and either capacity rejection reach exact abort4 reason3/detail0. Only the length
cache changes; memory and atom frontier are retained. The hit33 world and caller
are explicit, and every later BrowserRun is empty and stays at this terminal.
Source representation, finite token bounds and concrete bindings are premises;
no successful creation, machine run or future failure certificate is supplied. -/
theorem capacity_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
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
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296)
    (limit : Nat) (atomGlobal : Global) (requireAddress : Nat)
    (atomBinding : inst.globs[6]? = some 6) (atomLookup : s.globals[6]? = some atomGlobal)
    (atomValue : atomGlobal.val = .int32 (BitVec.ofNat 32 limit)) (limitFits : limit < 4294967296)
    (requireBinding : inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortAddress : Nat) (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (missing : X86.firstInitialName token (builtins++full)=none)
    (failed : limit<finish+token.length+1 ∨ 32768<finish+token.length+1) :
    ∃ actions out hole, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,out,hitWorld w 33⟩ ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 3,.int32 0] hole) ∧
      ∀ later final, BrowserRun b later
        ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,out,hitWorld w 33⟩ final →
        later=[] ∧ final=⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,out,hitWorld w 33⟩ := by
  let cached := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  obtain ⟨searchActions,finalFrame,search,post⟩ := intern_search_call b s caller inst m w scratch finish token
    builtins full address cache frontier context instanceEq binding closure cacheBinding cacheLookup frontierBinding
    frontierLookup frontierValue finishBound builtinNames count fullNames tokenStored tokenNonzero tokenBound tokenFits
  have state := (post missing).1
  have cachedContext := context.afterCache cache (BitVec.ofNat 32 token.length)
  have frontierRetained : cached.globals[2]?=some frontier := by
    rw [global_write_other _ 7 2 _ _ (by decide)]; exact frontierLookup
  have atomRetained : cached.globals[6]?=some atomGlobal := by
    rw [global_write_other _ 7 6 _ _ (by decide)]; exact atomLookup
  have requireRetained : cached.funcs[requireAddress]?=some
      (.funcNative finalFrame.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody) := by
    rw [state.instanceEq]; exact requireClosure
  obtain ⟨createActions,out,hole,create,pending,terminal⟩ := intern_creation_capacity_terminal b cached caller
    finalFrame w finish token.length limit frontier atomGlobal cachedContext.hitAddress requireAddress abortAddress
    state.length state.fullLocals (by rw [state.instanceEq]; exact frontierBinding) frontierRetained frontierValue
    (by rw [state.instanceEq]; exact atomBinding) atomRetained atomValue
    (by rw [state.instanceEq]; exact cachedContext.hitBinding) cachedContext.hitClosure
    (by rw [state.instanceEq]; exact requireBinding) requireRetained
    (by rw [state.instanceEq]; exact abortBinding) abortClosure (by omega) limitFits failed
  have search' : BrowserRun b searchActions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨cached,caller,[.local 1 finalFrame [.label 1 [] (toEList internNewSuffix)]],w⟩ := by
    simpa only [missing,internDynamicResultCode,internDynamicResultWorld,cached] using search
  exact ⟨searchActions++createActions,out,hole,browser_run_trans search' create,pending,terminal⟩
/-- Specialization to the original ordered names. The separate fast table adds
no source names, and a genuine original lookup miss gives the full-call failure. -/
theorem original_capacity_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch finish : Nat) (token : List X86.Byte)
    (dynamic : List (Nat × List X86.Byte)) (address : Nat) (cache frontier : Global)
    (context : InternContext s inst m scratch) (instanceEq : caller.inst = inst)
    (binding : inst.funcs[28]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternFallbackRepair.body))
    (cacheBinding : inst.globs[7]? = some 7) (cacheLookup : s.globals[7]? = some cache)
    (frontierBinding : inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (frontierValue : frontier.val = .int32 (BitVec.ofNat 32 finish)) (finishBound : finish≤32768)
    (builtinNames : InternNamesStored m 0 InitialBuiltins.records)
    (fullNames : InternDynamicStored m 0 finish (InitialBuiltins.originalRecords++dynamic))
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296)
    (limit : Nat) (atomGlobal : Global) (requireAddress : Nat)
    (atomBinding : inst.globs[6]? = some 6) (atomLookup : s.globals[6]? = some atomGlobal)
    (atomValue : atomGlobal.val = .int32 (BitVec.ofNat 32 limit)) (limitFits : limit < 4294967296)
    (requireBinding : inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortAddress : Nat) (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (missing : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic)=none)
    (failed : limit<finish+token.length+1 ∨ 32768<finish+token.length+1) :
    ∃ actions out hole, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,out,hitWorld w 33⟩ ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 3,.int32 0] hole) ∧
      ∀ later final, BrowserRun b later
        ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,out,hitWorld w 33⟩ final →
        later=[] ∧ final=⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,out,hitWorld w 33⟩ := by
  have fullMissing : X86.firstInitialName token
      (InitialBuiltins.records++(InitialBuiltins.originalRecords++dynamic))=none := by
    simpa only [InternFallbackRepair.full_lookup] using missing
  exact capacity_terminal b s caller inst m w scratch finish token InitialBuiltins.records
    (InitialBuiltins.originalRecords++dynamic) address cache frontier context instanceEq binding closure
    cacheBinding cacheLookup frontierBinding frontierLookup frontierValue finishBound
    builtinNames InitialBuiltins.count fullNames tokenStored tokenNonzero tokenBound tokenFits
    limit atomGlobal requireAddress atomBinding atomLookup atomValue limitFits requireBinding requireClosure
    abortAddress abortBinding abortClosure fullMissing failed

end SectorLisp.WasmBridge.RepairedIntern
#print axioms SectorLisp.WasmBridge.RepairedIntern.capacity_terminal

#print axioms SectorLisp.WasmBridge.RepairedIntern.original_capacity_terminal
