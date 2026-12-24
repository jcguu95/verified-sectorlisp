import SectorLispWasm.InternRepresentation
import SectorLisp.X86.InternSemantics

namespace SectorLisp.WasmBridge
open Wasm

/-- Independent physical result memory: existing names retain it; creation writes one terminated name. -/
def internResultMemory (m : Memory) (token : List X86.Byte) (records : List (Nat × List X86.Byte)) (finish : Nat) : Memory :=
  match X86.firstInitialName token records with
  | some _ => m
  | none => internCreatedMemory m finish token

def internResultStore (s : StoreRecord) (m : Memory) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat) (cache frontier : Global) : StoreRecord :=
  let cached := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  match X86.firstInitialName token records with
  | some _ => cached
  | none => writeGlobal (internMemoryStore cached (internCreatedMemory m finish token)) 2 frontier
      (.int32 (BitVec.ofNat 32 (finish+token.length+1)))

def internResultWorld (w : HostWorld) (token : List X86.Byte) (records : List (Nat × List X86.Byte)) : HostWorld :=
  match X86.firstInitialName token records with
  | some _ => hitWorld w 32
  | none => hitWorld w 33

/-- Complete actual native call28 implements the original independent ordered-name specification.
All search, comparison, creation, require, copy, NUL and return executions are constructed.
Only representation, concrete bindings and finite successful-path resource bounds are premises. -/
theorem intern_correct (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch finish : Nat) (token : List X86.Byte)
    (builtins dynamic : List (Nat × List X86.Byte)) (address : Nat) (cache frontier : Global)
    (context : InternContext s inst m scratch) (instanceEq : caller.inst = inst)
    (binding : inst.funcs[28]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternBody.body))
    (cacheBinding : inst.globs[7]? = some 7) (cacheLookup : s.globals[7]? = some cache)
    (frontierBinding : inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (frontierValue : frontier.val = .int32 (BitVec.ofNat 32 finish)) (finishBound : finish≤32768)
    (builtinNames : InternNamesStored m 0 builtins) (count : builtins.length=12)
    (dynamicNames : InternDynamicStored m 478 finish dynamic)
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296)
    (limit : Nat) (atomGlobal : Global) (requireAddress : Nat)
    (atomBinding : inst.globs[6]? = some 6) (atomLookup : s.globals[6]? = some atomGlobal)
    (atomValue : atomGlobal.val = .int32 (BitVec.ofNat 32 limit)) (limitFits : limit < 4294967296)
    (requireBinding : inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (newRoom : X86.firstInitialName token (builtins++dynamic)=none →
      finish+token.length+1 ≤ limit ∧ finish+token.length+1 ≤ 32768 ∧ finish+token.length+1 ≤ scratch) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨internResultStore s m token (builtins++dynamic) finish cache frontier,caller,
        [const32 (BitVec.ofNat 32 (X86.internName token (builtins++dynamic) finish).symbol)],
        internResultWorld w token (builtins++dynamic)⟩ := by
  let cached := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  obtain ⟨searchActions,finalFrame,search,post⟩ := intern_search_call b s caller inst m w scratch finish token
    builtins dynamic address cache frontier context instanceEq binding closure cacheBinding cacheLookup frontierBinding
    frontierLookup frontierValue finishBound builtinNames count dynamicNames tokenStored tokenNonzero tokenBound tokenFits
  cases lookup : X86.firstInitialName token (builtins++dynamic) with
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

/-- The exact machine result memory represents the source's old-or-one-new ordered table. -/
theorem intern_result_representation (m : Memory) (token : List X86.Byte)
    (builtins dynamic : List (Nat × List X86.Byte)) (finish : Nat)
    (builtinNames : InternNamesStored m 0 builtins) (dynamicNames : InternDynamicStored m 478 finish dynamic)
    (nonzero : NoNul token)
    (newLayout : X86.firstInitialName token (builtins++dynamic)=none →
      (∀ (j offset : Nat) (name : List X86.Byte), builtins[j]? = some (offset,name) → offset+name.length < finish) ∧
      finish+token.length+1 ≤ lengthMem m ∧ finish+token.length+1 ≤ 32768) :
    ∃ dynamicResult,
      (X86.internName token (builtins++dynamic) finish).records = builtins++dynamicResult ∧
      InternNamesStored (internResultMemory m token (builtins++dynamic) finish) 0 builtins ∧
      InternDynamicStored (internResultMemory m token (builtins++dynamic) finish) 478
        (X86.internName token (builtins++dynamic) finish).finish dynamicResult := by
  cases lookup : X86.firstInitialName token (builtins++dynamic) with
  | some symbol =>
    exact ⟨dynamic,by simp only [X86.internName,lookup],
      by simpa only [internResultMemory,lookup] using builtinNames,
      by simpa only [internResultMemory,X86.internName,lookup] using dynamicNames⟩
  | none =>
    obtain ⟨before,room,atom⟩ := newLayout lookup
    refine ⟨dynamic++[(finish,token)],?_,?_,?_⟩
    · simp only [X86.internName,lookup,List.append_assoc]
    · simpa only [internResultMemory,lookup] using builtinNames.created finish token before room atom
    · simpa only [internResultMemory,X86.internName,lookup] using dynamicNames.appendCreated token nonzero room atom

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_correct
#print axioms SectorLisp.WasmBridge.intern_result_representation
