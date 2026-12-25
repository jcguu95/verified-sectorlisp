import SectorLispWasm.RepairedInitializedEvaluator
import SectorLispWasm.RepairedReadPendingAny

namespace SectorLisp.WasmBridge.RepairedReader.ParseBoundary
open Wasm SlispCompiler.Wasm

/-- Exact exported cache assignment made by parse(), before its pending reset. -/
def cacheStore (env : EvaluatorRuntime) (s : StoreRecord) (cache : I32) : StoreRecord :=
  writeGlobal s 7 {env.cacheTemplate with val:=.int32 cache} (.int32 0)

theorem cache_state {env : EvaluatorRuntime} {count fuel finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m) :
    EvaluatorState env count fuel finish steps 0 pending scratch hits (cacheStore env s cache) m := by
  have other (index : Nat) (different : 7≠index) :
      (cacheStore env s cache).globals[index]?=s.globals[index]? :=
    global_write_other _ _ _ _ _ different
  refine ⟨⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,state.memory⟩,
    ?_,?_,?_,state.finishBound⟩,?_,?_⟩
  · rw [other 1 (by decide)]; exact state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · exact global_write_lookup s 7 _ _ state.cacheLookup
  · rw [other 8 (by decide)]; exact state.pendingLookup
  · rw [other 9 (by decide)]; exact state.scratchLookup
  · rw [other 2 (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup
  · rw [other 0 (by decide)]; exact state.initialLookup
  · rw [other 11 (by decide)]; exact state.dynamicLookup

/-- Actual parse() cache=0, pending=0 writes. No fuel, steps or memory reset. -/
def store (env : EvaluatorRuntime) (s : StoreRecord) (cache pending : I32) : StoreRecord :=
  readResetStore env.toReadRuntime (cacheStore env s cache) pending 0

/-- Source boundary for clearEffects() and optional evaluate(root,input).
No input replacement retains the parser's remaining queue; a supplied input replaces it. -/
def source (st : AssemblyLisp.EvalState) (input : Option (List X86.BiosKey)) : AssemblyLisp.EvalState :=
  {st with cache:=0,world:={st.world with keys:=input.getD st.world.keys,teletype:=[]}}

def host (w : HostWorld) (input : Option (List X86.BiosKey)) : HostWorld :=
  match input with
  | none => {w with output:=[],events:=[],rules:=[]}
  | some keys => {w with keys:=keys.map (fun key=>extendedByte key.ascii),position:=0,output:=[],events:=[],rules:=[]}

theorem named_state {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat} {steps pending hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (named : NamedEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (input : Option (List X86.BiosKey)) :
    NamedEvaluationState env bounds (source st input) names fuel steps 0 hits
      (store env s (BitVec.ofNat 32 st.cache.toNat) pending) m dynamic := by
  refine ⟨⟨?_,⟨named.state.memory.toAssocMemory,named.state.memory.atomMemory,named.state.memory.atoms⟩,
    named.state.names,named.state.pages,named.state.protectedAtoms⟩,named.records⟩
  change EvaluatorState env st.data.next fuel names.finish steps 0 0
    (BitVec.ofNat 32 bounds.scratch) hits (store env s (BitVec.ofNat 32 st.cache.toNat) pending) m
  exact (cache_state named.state.runtime).afterPendingReset (raw:=0)

theorem input {w : HostWorld} {st : AssemblyLisp.EvalState}
    (compatible : ScanInput w st.world.keys) (replacement : Option (List X86.BiosKey)) :
    ScanInput (host w replacement) (source st replacement).world.keys := by
  cases replacement with
  | none => exact compatible
  | some keys => simp [ScanInput,host,source]

theorem memory (env : EvaluatorRuntime) (s : StoreRecord) (cache pending : I32) :
    (store env s cache pending).mems=s.mems := rfl

theorem accounting (env : EvaluatorRuntime) (s : StoreRecord) (cache pending : I32) :
    (store env s cache pending).globals[3]?=s.globals[3]? ∧
    (store env s cache pending).globals[4]?=s.globals[4]? := by
  constructor <;> unfold store cacheStore readResetStore <;>
    rw [global_write_other _ 8 _ _ _ (by decide),global_write_other _ 7 _ _ _ (by decide)]

theorem cleared (w : HostWorld) (replacement : Option (List X86.BiosKey)) :
    (host w replacement).output=[] ∧ (host w replacement).events=[] ∧
    (host w replacement).rules=[] ∧ (host w replacement).mutations=w.mutations :=
by
  cases replacement <;> exact ⟨rfl,rfl,rfl,rfl⟩

end SectorLisp.WasmBridge.RepairedReader.ParseBoundary
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.cache_state
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.named_state
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.input
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.memory
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.accounting
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.cleared
