import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedCollectorMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Exact data correspondence between the two existing single-module runtime
contracts. These are bindings/templates/capacity facts, never execution or
correctness fields. Module initialization must still establish them. -/
structure EvaluatorCopyProfile (env : EvaluatorRuntime) where
  runtime : CopyRuntime
  instanceEq : runtime.inst=env.inst
  funcsEq : runtime.funcs=env.funcs
  countEq : runtime.countTemplate=env.countTemplate
  fuelEq : runtime.fuelTemplate=env.fuelTemplate
  stepsEq : runtime.stepsTemplate=env.stepsTemplate
  limitEq : runtime.limit=env.heapLimit
  limitGlobalEq : runtime.limitGlobal = ({env.heapLimitTemplate with val:=.int32 (BitVec.ofNat 32 env.heapLimit)} : Global)

/-- The ACTUAL returned collector state and global frame restore every common
reader/evaluator global. Cache/pending/frontier/initial0/dynamic11 survive; only
count/fuel/steps change. No full evaluator successor is assumed. -/
theorem EvaluatorState.afterCollector {env : EvaluatorRuntime} (profile : EvaluatorCopyProfile env)
    {heap : Heap} {count next fuel finish used : Nat} {steps cache pending scratch hits : I32}
    {s s' : StoreRecord} {m m' : Memory}
    (initial : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (post : CollectedState profile.runtime heap next (fuel-used) (steps+BitVec.ofNat 32 used) s' m')
    (frame : PairlisStoreFrame s s') :
    EvaluatorState env next (fuel-used) finish (steps+BitVec.ofNat 32 used) cache pending scratch hits s' m' := by
  refine ⟨⟨⟨post.funcs.trans profile.funcsEq,?_,?_,?_,?_,?_,?_,?_,post.fuelFits,post.memory⟩,
    ?_,?_,?_,initial.finishBound⟩,?_,?_⟩
  · simpa only [profile.countEq] using post.countLookup
  · simpa only [profile.fuelEq] using post.fuelLookup
  · simpa only [profile.stepsEq] using post.stepsLookup
  · rw [frame 7 (by decide) (by decide) (by decide)]; exact initial.cacheLookup
  · rw [frame 8 (by decide) (by decide) (by decide)]; exact initial.pendingLookup
  · rw [frame 9 (by decide) (by decide) (by decide)]; exact initial.scratchLookup
  · have bound:=post.nextBound
    rw [profile.limitEq] at bound
    exact Nat.lt_of_le_of_lt bound env.heapLimitFits
  · rw [frame 2 (by decide) (by decide) (by decide)]; exact initial.frontierLookup
  · rw [frame 6 (by decide) (by decide) (by decide)]; exact initial.atomLookup
  · simpa only [profile.limitGlobalEq] using post.limitLookup
  · rw [frame 0 (by decide) (by decide) (by decide)]; exact initial.initialLookup
  · rw [frame 11 (by decide) (by decide) (by decide)]; exact initial.dynamicLookup

/-- The actual returned collector pages/type/maximum retain the scanner budget
when both existing runtime contracts use the SAME declared maximum. -/
theorem ScanMemory.afterCollector {env : CopyRuntime} {bounds : ScanBounds} {heap : Heap}
    {next fuel : Nat} {steps : I32} {s : StoreRecord} {m : Memory}
    (post : CollectedState env heap next fuel steps s m) (maximum : env.maxPages=bounds.maxPages) :
    ScanMemory bounds m := by
  refine ⟨post.address,?_,?_⟩
  · simpa only [maximum] using post.pages
  · simpa only [maximum] using post.maximum

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterCollector
#print axioms SectorLisp.WasmBridge.RepairedReader.ScanMemory.afterCollector
