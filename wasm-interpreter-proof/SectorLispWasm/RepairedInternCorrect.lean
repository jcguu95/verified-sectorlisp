import SectorLispWasm.RepairedInternSearch
import SectorLispWasm.InternCorrect
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedIntern
open Wasm
/-- Complete actual native call28 implements the original independent ordered-name specification.
All search, comparison, creation, require, copy, NUL and return executions are constructed.
Only representation, concrete bindings and finite successful-path resource bounds are premises. -/
theorem intern_correct (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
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
    (newRoom : X86.firstInitialName token (builtins++full)=none →
      finish+token.length+1 ≤ limit ∧ finish+token.length+1 ≤ 32768 ∧ finish+token.length+1 ≤ scratch) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨internResultStore s m token (builtins++full) finish cache frontier,caller,
        [const32 (BitVec.ofNat 32 (X86.internName token (builtins++full) finish).symbol)],
        internResultWorld w token (builtins++full)⟩ := by
  let cached := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  obtain ⟨searchActions,finalFrame,search,post⟩ := intern_search_call b s caller inst m w scratch finish token
    builtins full address cache frontier context instanceEq binding closure cacheBinding cacheLookup frontierBinding
    frontierLookup frontierValue finishBound builtinNames count fullNames tokenStored tokenNonzero tokenBound tokenFits
  cases lookup : X86.firstInitialName token (builtins++full) with
  | some symbol =>
    refine ⟨searchActions,?_⟩
    simpa only [internResultStore,internResultWorld,X86.internName,lookup,internDynamicResultCode,internDynamicResultWorld]
      using search
  | none =>
    have state := (post lookup).1
    obtain ⟨capacity,atom,disjoint⟩ := newRoom lookup
    have cachedContext := context.afterCache cache (BitVec.ofNat 32 token.length)
    have frontierRetained : cached.globals[2]? = some frontier := by
      rw [global_write_other _ 7 2 _ _ (by decide)]; exact frontierLookup
    have atomRetained : cached.globals[6]? = some atomGlobal := by
      rw [global_write_other _ 7 6 _ _ (by decide)]; exact atomLookup
    have requireRetained : cached.funcs[requireAddress]? = some (.funcNative finalFrame.inst
        (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody) := by
      rw [state.instanceEq]; exact requireClosure
    obtain ⟨createActions,create⟩ := intern_creation_correct b cached caller finalFrame m w finish scratch limit token
      frontier cachedContext.scratchGlobal atomGlobal cachedContext.hitAddress requireAddress state.length state.fullLocals
      (by rw [state.instanceEq]; exact frontierBinding) frontierRetained frontierValue
      (by rw [state.instanceEq]; exact cachedContext.scratchBinding) cachedContext.scratchLookup cachedContext.scratchValue
      (by rw [state.instanceEq]; exact atomBinding) atomRetained atomValue
      (by rw [state.instanceEq]; exact cachedContext.hitBinding) cachedContext.hitClosure
      (by rw [state.instanceEq]; exact requireBinding) requireRetained
      (by rw [state.instanceEq]; exact cachedContext.memoryBinding) cachedContext.memoryLookup
      tokenStored limitFits capacity atom tokenFits (by have page:=context.atomMemory; omega) disjoint
    have search' : BrowserRun b searchActions
        ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
        ⟨cached,caller,[.local 1 finalFrame [.label 1 [] (toEList internNewSuffix)]],w⟩ := by
      simpa only [lookup,internDynamicResultCode,internDynamicResultWorld,cached] using search
    refine ⟨searchActions ++ createActions,?_⟩
    simpa only [internResultStore,internResultWorld,X86.internName,lookup,cached] using browser_run_trans search' create

/-- The actual repaired native call returns the ORIGINAL source intern result,
for every byte token and arbitrary appended names. The fast table introduces no
extra source records; representation and successful-path resource bounds are explicit. -/
theorem original_correct (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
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
    (newRoom : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic)=none →
      finish+token.length+1 ≤ limit ∧ finish+token.length+1 ≤ 32768 ∧ finish+token.length+1 ≤ scratch) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨internResultStore s m token (InitialBuiltins.originalRecords++dynamic) finish cache frontier,caller,
        [const32 (BitVec.ofNat 32 (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).symbol)],
        internResultWorld w token (InitialBuiltins.originalRecords++dynamic)⟩ := by
  have room : X86.firstInitialName token
      (InitialBuiltins.records++(InitialBuiltins.originalRecords++dynamic))=none →
      finish+token.length+1≤limit ∧ finish+token.length+1≤32768 ∧ finish+token.length+1≤scratch := by
    simpa only [InternFallbackRepair.full_lookup] using newRoom
  obtain ⟨actions,run⟩ := intern_correct b s caller inst m w scratch finish token
    InitialBuiltins.records (InitialBuiltins.originalRecords++dynamic) address cache frontier
    context instanceEq binding closure cacheBinding cacheLookup frontierBinding frontierLookup
    frontierValue finishBound builtinNames InitialBuiltins.count fullNames tokenStored tokenNonzero
    tokenBound tokenFits limit atomGlobal requireAddress atomBinding atomLookup atomValue limitFits
    requireBinding requireClosure room
  refine ⟨actions,?_⟩
  cases lookup : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic) <;>
    simpa only [internResultStore,internResultWorld,X86.internName,InternFallbackRepair.full_lookup,lookup] using run

/-- Old-or-one-new original source records are represented by the actual result memory.
This uses the full chain from zero and preserves the separate fast pointer table. -/
theorem original_representation (m : Memory) (token : List X86.Byte)
    (dynamic : List (Nat × List X86.Byte)) (finish : Nat)
    (builtinNames : InternNamesStored m 0 InitialBuiltins.records)
    (fullNames : InternDynamicStored m 0 finish (InitialBuiltins.originalRecords++dynamic))
    (nonzero : NoNul token)
    (newLayout : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic)=none →
      (∀ (j offset : Nat) (name : List X86.Byte), InitialBuiltins.records[j]?=some (offset,name) → offset+name.length<finish) ∧
      finish+token.length+1≤lengthMem m ∧ finish+token.length+1≤32768) :
    ∃ dynamicResult,
      (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).records=
        InitialBuiltins.originalRecords++dynamicResult ∧
      InternNamesStored (internResultMemory m token (InitialBuiltins.originalRecords++dynamic) finish) 0 InitialBuiltins.records ∧
      InternDynamicStored (internResultMemory m token (InitialBuiltins.originalRecords++dynamic) finish) 0
        (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).finish
        (InitialBuiltins.originalRecords++dynamicResult) := by
  cases lookup : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic) with
  | some symbol =>
    exact ⟨dynamic,by simp only [X86.internName,lookup],
      by simpa only [internResultMemory,lookup] using builtinNames,
      by simpa only [internResultMemory,X86.internName,lookup] using fullNames⟩
  | none =>
    obtain ⟨before,room,atom⟩ := newLayout lookup
    refine ⟨dynamic++[(finish,token)],?_,?_,?_⟩
    · simp only [X86.internName,lookup,List.append_assoc]
    · simpa only [internResultMemory,lookup] using builtinNames.created finish token before room atom
    · simpa only [internResultMemory,X86.internName,lookup,List.append_assoc] using
        fullNames.appendCreated token nonzero room atom
end SectorLisp.WasmBridge.RepairedIntern
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_correct
#print axioms SectorLisp.WasmBridge.RepairedIntern.original_correct
#print axioms SectorLisp.WasmBridge.RepairedIntern.original_representation
