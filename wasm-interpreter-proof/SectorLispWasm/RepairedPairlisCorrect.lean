import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedPairlisAllocation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Generic native NIL invocation, without imposing the reader's particular cache encoding. -/
theorem pairlis_nil_call (env : AssocRuntime) (b : HostBindings) (count fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (arguments environment : Ptr)
    (state : ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 0,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,[const32 (runtimeWord environment)],hitWorld w 20⟩ := by
  let f : Frame:={inst:=env.inst,locs:=[.int32 0,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32,.i32,.i32]}
  have native:=read_native_tick_entry state positive caller instanceEq 14 env.pairlisAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32]
    [.int32 0,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (BindingBody.pairlisCheck++BindingBody.pairlisRest) env.pairlisBinding env.pairlisClosure rfl
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans native b w
  have state':=state.afterTick positive
  obtain ⟨suffixActions,suffix⟩:=pairlis_nil_after_tick b
    (scanTickStore env.toScanRuntime s fuel steps) caller f w
    (runtimeWord environment) env.hitAddress (toEList BindingBody.pairlisRest)
    (by simp [f]) (by simp [f]) env.hitBinding (by rw [state'.funcs]; exact env.hitClosure)
  refine ⟨entryActions++suffixActions,?_⟩
  simpa only [f,vToEList,toEList,List.map_cons,List.map_nil,List.map_append,List.cons_append,
    List.nil_append,const32] using browser_run_trans entryRun suffix

/-- Uniform native Pairlis simulation. Only source cost, final source allocation capacity,
concrete closures and common memory/state invariants are inputs; no future run is assumed. -/
def PairlisSimulation (env : AssocRuntime) (bounds : ScanBounds) (st : Lisp.State)
    (parameters arguments environment : Ptr) (out : Lisp.State) (result : Ptr) (cost : Nat) : Prop :=
  ∀ (fuel finish : Nat) (steps cache pending : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
    ReadRuntimeState env.toReadRuntime st.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) s m →
    AssocMemory st.heap st.next m → ReadMemory env.toReadRuntime st.heap st.next finish dynamic m →
    ScanMemory bounds m → cellAddress env.heapLimit≤bounds.scratch → out.next≤env.heapLimit →
    Encodable environment → cost≤fuel → caller.inst=env.inst →
    ∃ actions s' m' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)],w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      ReadRuntimeState env.toReadRuntime out.next (fuel-cost) finish (steps+BitVec.ofNat 32 cost) cache pending
        (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      AssocMemory out.heap out.next m' ∧ ReadMemory env.toReadRuntime out.heap out.next finish dynamic m' ∧
      ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧ ScanEffects w w' [] ∧ PairlisStoreFrame s s' ∧ ScanPreserves m m' 65536

/-- Source induction constructs every actual recursive call14 and both allocations in
source order. The returned heap, result, counters, names and source I/O are exact. -/
theorem pairlis_cost_simulation (env : AssocRuntime) (bounds : ScanBounds)
    {st out : Lisp.State} {parameters arguments environment result : Ptr} {cost : Nat}
    (source : PairlisCost st parameters arguments environment out result cost) :
    PairlisSimulation env bounds st parameters arguments environment out result cost := by
  induction source with
  | nil st arguments environment =>
    intro fuel finish steps cache pending s m caller b w dynamic state memory names pages layout capacity encoded enough instanceEq
    have positive : 0<fuel := by omega
    obtain ⟨actions,run⟩:=pairlis_nil_call env b st.next fuel finish steps cache pending
      (BitVec.ofNat 32 bounds.scratch) s m caller w arguments environment state positive instanceEq
    refine ⟨actions,scanTickStore env.toScanRuntime s fuel steps,m,hitWorld w 20,?_,?_,memory,names,pages,Nat.le_refl _,ScanEffects.hit w 20,pairlis_tick_frame env.toReadRuntime s fuel steps,ScanPreserves.refl _ _⟩
    · exact run
    · exact state.afterTick positive
  | @binding st out parameters arguments environment p ps q qs result cost hp hq child ih =>
    intro fuel finish steps cache pending s m caller b w dynamic state memory names pages layout capacity encoded enough instanceEq
    have positive : 0<fuel := by omega
    have childGrowth : st.next+2≤out.next := by
      have growth:=(pairlis_cost_bounds child).2
      dsimp only [Lisp.alloc] at growth
      exact growth
    have room : st.next+2≤env.heapLimit := Nat.le_trans childGrowth capacity
    obtain ⟨_,_,_,_,_,ep,eqp⟩:=memory.fetch_cell hp
    obtain ⟨_,_,_,_,_,eq,eqs⟩:=memory.fetch_cell hq
    let s1:=scanTickStore env.toScanRuntime s fuel steps
    let f:=pairlisFieldsFrame env.inst parameters arguments environment p ps q qs
    let ready:=pairlisAllocatedFrame env.inst parameters arguments environment p ps q qs (.cell st.next)
    have state1:=state.afterTick positive
    obtain ⟨entryActions,entryRun⟩:=pairlis_binding_entry env b st fuel finish steps cache pending
      (BitVec.ofNat 32 bounds.scratch) s m caller w parameters arguments environment p ps q qs
      state memory positive instanceEq hp hq
    obtain ⟨allocActions,s2,m2,allocRun,state2,memory2,names2,pages2,growth2,envEncoded,frame2,bytes2⟩:=
      pairlis_allocations env bounds b st (fuel-1) finish (steps+1) cache pending s1 m (hitWorld w 21)
        parameters arguments environment p ps q qs dynamic state1 memory names pages
        (by omega) room layout ep eq encoded
    obtain ⟨childActions,s3,m3,w3,childRun,state3,memory3,names3,pages3,growth3,effects3,frame3,bytes3⟩:=
      ih (fuel-1-2) finish (steps+1+2) cache pending s2 m2 ready b (hitWorld w 21) dynamic
        state2 memory2 names2 pages2 layout capacity envEncoded (by omega) rfl
    have body:=browser_run_trans allocRun childRun
    have returned:=browser_native_return b s1 s3 caller f ready (hitWorld w 21) w3 (allocActions++childActions)
      (toEList (pairlisAllocFirst++pairlisAllocRest)) (runtimeWord result) body
    refine ⟨_,s3,m3,w3,browser_run_trans entryRun returned,?_,memory3,names3,pages3,Nat.le_trans growth2 growth3,?_,(pairlis_tick_frame env.toReadRuntime s fuel steps).trans (frame2.trans frame3),bytes2.trans bytes3⟩
    · have fuelEq : fuel-1-2-cost=fuel-(3+cost) := by omega
      have stepsEq : steps+1+2+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (3+cost) := by
        have three : (1:I32)+2=BitVec.ofNat 32 3 := rfl
        rw [BitVec.add_assoc steps 1 2,BitVec.add_assoc,three,←BitVec.ofNat_add]
      simpa only [fuelEq,stepsEq] using state3
    · simpa only [List.nil_append] using (ScanEffects.hit w 21).trans effects3

/-- Every original finite Pairlis derivation supplies a finite tick budget for complete
native simulation. The specification's binding/allocation order is preserved. -/
theorem pairlis_simulation (env : AssocRuntime) (bounds : ScanBounds)
    {st out : Lisp.State} {parameters arguments environment result : Ptr}
    (source : AssemblyLisp.Pairlis st parameters arguments environment out result) :
    ∃ cost, PairlisSimulation env bounds st parameters arguments environment out result cost := by
  obtain ⟨cost,budget⟩:=pairlis_cost_exists source
  exact ⟨cost,pairlis_cost_simulation env bounds budget⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_nil_call
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_cost_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_simulation
