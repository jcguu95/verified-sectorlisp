import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedAssocSelection

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- All globals outside the two tick counters are retained. This includes evaluator
initial-count/table bookkeeping as well as the tracked reader globals. -/
def AssocGlobalFrame (s s' : StoreRecord) : Prop := ∀ index, index≠3 → index≠4 → s'.globals[index]?=s.globals[index]?

theorem assoc_tick_frame (env : ReadRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) :
    AssocGlobalFrame s (scanTickStore env.toScanRuntime s fuel steps) := by
  intro index fuelDifferent stepsDifferent
  unfold scanTickStore tickStore
  rw [global_write_other _ 4 index _ _ stepsDifferent.symm,global_write_other _ 3 index _ _ fuelDifferent.symm]

/-- Native call13, its one tick and full source-derived guard/field prelude. -/
theorem assoc_call_prefix (env : AssocRuntime) (heap : Heap) (count fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (key environment binding tail other value : Ptr)
    (state : ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m)
    (memory : AssocMemory heap count m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (envFetch : Lisp.fetch heap environment=some (binding,tail))
    (bindingFetch : Lisp.fetch heap binding=some (other,value)) :
    ReduceTrans (s,caller,[const32 (runtimeWord key),const32 (runtimeWord environment),.basic (.call 13)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (assocFieldsFrame env.inst key environment binding tail other value)
          [.label 1 [] (toEList (assocSelection++assocMiss))]]) := by
  have native:=read_native_tick_entry state positive caller instanceEq 13 env.assocAddress [.i32,.i32]
    [.i32,.i32,.i32,.i32] [.int32 (runtimeWord key),.int32 (runtimeWord environment)]
    BindingBody.assocRest env.assocBinding env.assocClosure rfl
  have prelude:=assoc_prefix_correct env heap count (fuel-1) finish (steps+1) cache pending scratch
    (scanTickStore env.toScanRuntime s fuel steps) m key environment binding tail other value
    (state.afterTick positive) memory envFetch bindingFetch
  have prelude' : ReduceTrans
      (scanTickStore env.toScanRuntime s fuel steps,assocEntryFrame env.inst key environment,toEList BindingBody.assocRest)
      (scanTickStore env.toScanRuntime s fuel steps,assocFieldsFrame env.inst key environment binding tail other value,
        toEList (assocSelection++assocMiss)) := by
    simpa only [ReduceTrans,ReduceTuple,assoc_rest_exact,toEList,List.map_append,List.nil_append,List.append_assoc] using
      reduceTrans_append prelude (toEList (assocSelection++assocMiss))
  have entered : ReduceTrans (s,caller,[const32 (runtimeWord key),const32 (runtimeWord environment),.basic (.call 13)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (assocEntryFrame env.inst key environment) [.label 1 [] (toEList BindingBody.assocRest)]]) := by
    simpa [vToEList,nZeros,assocEntryFrame,const32,Int.zero,bitzero] using native
  exact entered.trans (reduceTrans_native_context prelude' caller 1)

/-- Uniform full lookup simulation. Source cost controls fuel; all recursive execution
is constructed from source induction. The contract contains no future callee/body run. -/
def AssocSimulation (env : AssocRuntime) (heap : Heap) (key environment result : Ptr) (cost : Nat) : Prop :=
  ∀ (count fuel finish : Nat) (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld),
    ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m →
    AssocMemory heap count m → Encodable key → cost≤fuel → caller.inst=env.inst →
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord key),const32 (runtimeWord environment),.basic (.call 13)],w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      ReadRuntimeState env.toReadRuntime count (fuel-cost) finish (steps+BitVec.ofNat 32 cost) cache pending scratch s' m ∧
      ScanEffects w w' [] ∧ s'.mems=s.mems ∧ AssocGlobalFrame s s'

/-- Every finite source-only cost derivation realizes complete native assoc13,
including all misses and final hit, exact result/counters and no input/output/allocation. -/
theorem assoc_cost_simulation (env : AssocRuntime) {heap : Heap} {key environment result : Ptr} {cost : Nat}
    (source : AssocCost heap key environment result cost) : AssocSimulation env heap key environment result cost := by
  induction source with
  | @hit environment binding tail value envFetch bindingFetch =>
    intro count fuel finish steps cache pending scratch s m caller b w state memory encoded enough instanceEq
    have positive : 0<fuel := by omega
    let s1:=scanTickStore env.toScanRuntime s fuel steps
    have state1:=state.afterTick positive
    have prelude:=assoc_call_prefix env heap count fuel finish steps cache pending scratch s m caller
      key environment binding tail key value state memory positive instanceEq envFetch bindingFetch
    obtain ⟨prefixActions,prefixRun,_⟩:=browser_run_of_reduceTrans prelude b w
    obtain ⟨suffixActions,suffixRun⟩:=assoc_hit_suffix env b s1 caller w key environment binding tail value encoded state1.funcs
    refine ⟨prefixActions++suffixActions,s1,hitWorld w 18,browser_run_trans prefixRun suffixRun,?_,ScanEffects.hit w 18,?_,assoc_tick_frame env.toReadRuntime s fuel steps⟩
    · exact state1
    · rfl
  | @miss environment binding tail other value result cost envFetch bindingFetch different child ih =>
    intro count fuel finish steps cache pending scratch s m caller b w state memory encoded enough instanceEq
    have positive : 0<fuel := by omega
    have childEnough : cost≤fuel-1 := by omega
    let s1:=scanTickStore env.toScanRuntime s fuel steps
    let f:=assocFieldsFrame env.inst key environment binding tail other value
    have state1:=state.afterTick positive
    have prelude:=assoc_call_prefix env heap count fuel finish steps cache pending scratch s m caller
      key environment binding tail other value state memory positive instanceEq envFetch bindingFetch
    obtain ⟨prefixActions,prefixRun,_⟩:=browser_run_of_reduceTrans prelude b w
    obtain ⟨_,_,_,_,_,otherEncoded,_⟩:=memory.fetch_cell bindingFetch
    obtain ⟨missActions,missRun⟩:=assoc_miss_prefix env b s1 w key environment binding tail other value
      encoded otherEncoded different state1.funcs
    obtain ⟨childActions,s2,w2,childRun,state2,effects2,memory2,globals2⟩:=ih count (fuel-1) finish (steps+1)
      cache pending scratch s1 m f b (hitWorld w 19) state1 memory encoded childEnough rfl
    have body:=browser_run_trans missRun childRun
    have returned:=browser_native_return b s1 s2 caller f f w w2 (missActions++childActions)
      (toEList (assocSelection++assocMiss)) (runtimeWord result) body
    refine ⟨_,s2,w2,browser_run_trans prefixRun returned,?_,?_,memory2,?_⟩
    · have fuelEq : fuel-1-cost=fuel-(1+cost) := by omega
      have stepsEq : steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (1+cost) := by
        have one : (1:I32)=BitVec.ofNat 32 1 := rfl
        rw [BitVec.add_assoc,one,←BitVec.ofNat_add]
      simpa only [fuelEq,stepsEq] using state2
    · simpa only [List.nil_append] using (ScanEffects.hit w 19).trans effects2
    · intro index h3 h4
      exact (globals2 index h3 h4).trans (assoc_tick_frame env.toReadRuntime s fuel steps index h3 h4)

/-- Every original finite successful lookup supplies a finite budget for the complete
actual native simulation. Missing bindings are outside the source relation's domain. -/
theorem assoc_simulation (env : AssocRuntime) {heap : Heap} {key environment result : Ptr}
    (source : AssemblyLisp.Assoc heap key environment result) :
    ∃ cost, AssocSimulation env heap key environment result cost := by
  obtain ⟨cost,budget⟩:=assoc_cost_exists source
  exact ⟨cost,assoc_cost_simulation env budget⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_tick_frame
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_cost_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_simulation
