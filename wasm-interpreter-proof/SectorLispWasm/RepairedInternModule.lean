import SectorLispWasm.RepairedInternCorrect
import SectorLispWasm.RepairedData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedIntern
open Wasm RepairedInitialization

/-- Concrete function28 is the repaired closure of the current initialized module. -/
theorem native_binding : inst.funcs[28]?=some 28 := by rfl
theorem native_closure : RepairedData.store.funcs[28]?=some
    (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternFallbackRepair.body) := by rfl
/-- Concrete native require5 is retained by the same allocation. -/
theorem require_binding : inst.funcs[5]?=some 5 := by rfl
theorem require_closure : RepairedData.store.funcs[5]?=some
    (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody) := by rfl

/-- Deterministic current data writes provide BOTH fast-table and whole-image
name representations in the same actual initialized memory. -/
theorem initial_names : ∃ m : Memory,
    RepairedData.store.mems[0]?=some m ∧
    InternNamesStored m 0 InitialBuiltins.records ∧
    InternDynamicStored m 0 478 InitialBuiltins.originalRecords :=
  ⟨InitialData.memory,RepairedData.memory_lookup,InitialBuiltins.stored,
    InternFallbackRepair.full_names_stored⟩

/-- The original successful intern cache word is the exact extension of the source
16-bit cache, including non-ASCII token bytes. -/
theorem cache_word (token : List X86.Byte) (bound : token.length<32768) :
    BitVec.ofNat 32 token.length+1=BitVec.ofNat 32 (BitVec.ofNat 16 (token.length+1)).toNat :=
  intern_cache_source_word token.length (by omega)

/-- Both original intern outcomes retain the actual allocated function closures. -/
theorem result_funcs (s : StoreRecord) (m : Memory) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat) (cache frontier : Global) :
    (internResultStore s m token records finish cache frontier).funcs=s.funcs := by
  unfold internResultStore
  cases X86.firstInitialName token records <;> rfl

/-- Complete original-spec intern for the CURRENT decoded module, at any represented
runtime state retaining its actual allocated closures. No execution/callee-correctness
premise or ASCII restriction is introduced. -/
theorem shipped_correct (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (scratch finish : Nat) (token : List X86.Byte)
    (dynamic : List (Nat × List X86.Byte)) (cache frontier : Global)
    (funcsEq : s.funcs=RepairedData.store.funcs)
    (context : InternContext s inst m scratch) (instanceEq : caller.inst = inst)
    
    
     (cacheLookup : s.globals[7]? = some cache)
     (frontierLookup : s.globals[2]? = some frontier)
    (frontierValue : frontier.val = .int32 (BitVec.ofNat 32 finish)) (finishBound : finish≤32768)
    (builtinNames : InternNamesStored m 0 InitialBuiltins.records)
    (fullNames : InternDynamicStored m 0 finish (InitialBuiltins.originalRecords++dynamic))
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296)
    (limit : Nat) (atomGlobal : Global)
     (atomLookup : s.globals[6]? = some atomGlobal)
    (atomValue : atomGlobal.val = .int32 (BitVec.ofNat 32 limit)) (limitFits : limit < 4294967296)
    
    
    (newRoom : X86.firstInitialName token (InitialBuiltins.originalRecords++dynamic)=none →
      finish+token.length+1 ≤ limit ∧ finish+token.length+1 ≤ 32768 ∧ finish+token.length+1 ≤ scratch) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨internResultStore s m token (InitialBuiltins.originalRecords++dynamic) finish cache frontier,caller,
        [const32 (BitVec.ofNat 32 (X86.internName token (InitialBuiltins.originalRecords++dynamic) finish).symbol)],
        internResultWorld w token (InitialBuiltins.originalRecords++dynamic)⟩ := by
  exact original_correct b s caller inst m w scratch finish token dynamic 28 cache frontier
    context instanceEq native_binding (by rw [funcsEq]; exact native_closure)
    (by rfl) cacheLookup (by rfl) frontierLookup frontierValue finishBound builtinNames fullNames
    tokenStored tokenNonzero tokenBound tokenFits limit atomGlobal 5 (by rfl) atomLookup
    atomValue limitFits require_binding (by rw [funcsEq]; exact require_closure) newRoom
end SectorLisp.WasmBridge.RepairedIntern
#print axioms SectorLisp.WasmBridge.RepairedIntern.native_binding
#print axioms SectorLisp.WasmBridge.RepairedIntern.native_closure
#print axioms SectorLisp.WasmBridge.RepairedIntern.require_binding
#print axioms SectorLisp.WasmBridge.RepairedIntern.require_closure
#print axioms SectorLisp.WasmBridge.RepairedIntern.initial_names
#print axioms SectorLisp.WasmBridge.RepairedIntern.cache_word
#print axioms SectorLisp.WasmBridge.RepairedIntern.result_funcs
#print axioms SectorLisp.WasmBridge.RepairedIntern.shipped_correct
