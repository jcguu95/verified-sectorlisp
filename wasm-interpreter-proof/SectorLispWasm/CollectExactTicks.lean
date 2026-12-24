import SectorLispWasm.CopyExactTicks
import SectorLispWasm.CollectRefinement
import SectorLispWasm.CollectorCost
import SectorLispWasm.MoveByteFrame

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Strengthen the actual collector with exact native ticks from copied frontier
growth. Compaction and native16 entry/return add no tick. -/
theorem collect_body_exact_ticks {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    (represented : Represents src p v) (validSource : CopySourceValid src base) (valid : CopyPtrValid base p)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    (state : CopyRuntimeState env src src mark base base fuel steps s m)
    (sourceFuel : Nat) (depth : v.depth < sourceFuel)
    (budget : 3*v.cells+1 ≤ fuel) (space : base+v.cells ≤ env.limit)
    (b : HostBindings) (world : HostWorld) :
    ∃ r : CopyResult, ∃ used : Nat, ∃ s' : StoreRecord, ∃ f' : Frame, ∃ m' : Memory, ∃ w' : HostWorld, ∃ acts,
      copy src mark sourceFuel src base p = some r ∧
      BrowserRun b acts
        ⟨s,collectCallFrame env.inst (BitVec.ofNat 32 mark) (runtimeWord p),toEList CollectBody.body,world⟩
        ⟨s',f',[const32 (runtimeWord (mapPtr (C.renumber mark base) r.root))],w'⟩ ∧
      CollectedState env (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base))
        (fuel-used) (steps+BitVec.ofNat 32 used) s' m' ∧
      1 ≤ used ∧ used ≤ 3*v.cells+1 ∧ base ≤ r.next ∧ r.next ≤ base+v.cells ∧ used=1+3*(r.next-base) ∧ PairlisStoreFrame s s' ∧ lengthMem m≤lengthMem m' ∧ ScanPreserves m m' 65536 ∧ EvaluationEffects world w' [] := by
  let f0 := collectCallFrame env.inst (BitVec.ofNat 32 mark) (runtimeWord p)
  let f1 := collectBaseFrame f0 base
  have marker0 : f0.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) := by simp [f0,collectCallFrame]
  have input0 : f0.locs[1]? = some (.int32 (runtimeWord p)) := by simp [f0,collectCallFrame]
  have locals0 : 4 < f0.locs.length := by simp [f0,collectCallFrame,nZeros]
  have baseFits : base < 4294967296 := by have cap := env.limitFits; have bound := state.nextBound; omega
  obtain ⟨r,used,sCopy,mCopy,wCopy,copyActs,copied,called,post,usedLower,usedUpper,lower,upper,ticks,copyFrame,copyGrowth,copyBytes,copyEffects⟩ :=
    copy_correct_exact_ticks represented validSource valid src base fuel steps s m state sourceFuel depth budget space
      b f1 rfl world
  let root := runtimeWord (mapPtr (C.renumber mark base) r.root)
  let count := r.next-base
  let f2 := collectResultFrame f1 root count
  obtain ⟨entryActs,entry⟩ := collect_entry_execution b s sCopy f0 world wCopy mark base r.next p root
    {env.countTemplate with val := .int32 (BitVec.ofNat 32 base)}
    {env.countTemplate with val := .int32 (BitVec.ofNat 32 r.next)} copyActs
    marker0 input0 locals0 env.countBinding state.countLookup rfl post.countLookup rfl baseFits lower called
  obtain ⟨inst1,inst2,locals2,marker1,input1,base1,marker2,base2,root2,count2,cursor2⟩ :=
    collect_frame_locals env.inst mark base p root count
  have oldAgree : ∀ a, a < mark → src a = r.heap a := by
    intro a old
    exact ((collect_frame (copy_collect copied)).2 a old).symm
  have frontier : base+count = r.next := by dsimp [count]; omega
  have fits : cellAddress (base+count) < 4294967296 := by
    rw [frontier]
    have cap := env.addressBound
    have bound := post.nextBound
    unfold cellAddress at cap ⊢
    omega
  have covers : cellAddress (base+count) ≤ lengthMem mCopy := by rw [frontier]; exact post.covers
  have stored : HeapStored (stagingHeap src r.heap mark base) (base+count) (memoryView mCopy.data) := by
    rw [frontier]; exact post.stored
  obtain ⟨sMove,fMove,mMove,moved,result,compact,moveBytes⟩ := move_compact_byte_frame src r.heap mark base count
    sCopy f2 mCopy stored marker2 base2 count2 cursor2 locals2 env.memoryBinding post.memory state.order
    fits covers oldAgree
  have markerMove : fMove.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) :=
    (result.locals 0 (by decide) (by decide) (by decide)).trans marker2
  have countMove : fMove.locs[4]? = some (.int32 (BitVec.ofNat 32 count)) :=
    (result.locals 4 (by decide) (by decide) (by decide)).trans count2
  have rootMove : fMove.locs[3]? = some (.int32 root) :=
    (result.locals 3 (by decide) (by decide) (by decide)).trans root2
  have bindingMove : fMove.inst.globs[1]? = some 1 := by
    rw [result.instanceEq,inst2]; exact env.countBinding
  have countLookup : sMove.globals[1]? = some {env.countTemplate with val := .int32 (BitVec.ofNat 32 r.next)} := by
    rw [result.globals]; exact post.countLookup
  let sEnd := writeGlobal sMove 1 {env.countTemplate with val := .int32 (BitVec.ofNat 32 r.next)}
    (.int32 (BitVec.ofNat 32 (mark+count)))
  have finish := collect_suffix sMove fMove mark count root _ markerMove countMove rootMove bindingMove countLookup
  have finalState : CollectedState env (C.compactHeap r.heap mark base count) (mark+count)
      (fuel-used) (steps+BitVec.ofNat 32 used) sEnd mMove :=
    collect_state_after_move post result compact
  have finalFrame : PairlisStoreFrame s sEnd := by
    intro index h1 h3 h4
    rw [global_write_other sMove 1 index _ _ h1.symm,result.globals]
    exact copyFrame index h1 h3 h4
  let rest := toEList (CollectBody.move ++ CollectBody.suffix)
  have entryRest : BrowserRun b entryActs
      ⟨s,f0,toEList CollectBody.body,world⟩ ⟨sCopy,f2,rest,wCopy⟩ := by
    simpa only [appendBrowserConfig,CollectBody.body,rest,toEList,List.map_append,List.append_assoc,List.nil_append]
      using browser_run_append entry rest
  have movedRest : ReduceTrans (sCopy,f2,rest) (sMove,fMove,toEList CollectBody.suffix) := by
    simpa only [rest,toEList,List.map_append,List.nil_append] using
      reduceTrans_append moved (toEList CollectBody.suffix)
  obtain ⟨moveActs,moveRun,_⟩ := browser_run_of_reduceTrans (movedRest.trans finish) b wCopy
  exact ⟨r,used,sEnd,fMove,mMove,wCopy,_,copied,browser_run_trans entryRest moveRun,
    finalState,usedLower,usedUpper,lower,upper,ticks,finalFrame,by rw [result.length]; exact copyGrowth,copyBytes.trans moveBytes,copyEffects⟩

/-- Complete actual native collect invocation and caller return, under concrete closure/binding
and finite resources. The original body proof supplies every callee execution. -/
theorem collect_exact_ticks {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    (represented : Represents src p v) (validSource : CopySourceValid src base) (valid : CopyPtrValid base p)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    (state : CopyRuntimeState env src src mark base base fuel steps s m)
    (sourceFuel : Nat) (depth : v.depth < sourceFuel)
    (budget : 3*v.cells+1 ≤ fuel) (space : base+v.cells ≤ env.limit)
    (b : HostBindings) (caller : Frame) (same : caller.inst = env.inst) (world : HostWorld)
    (address : Nat) (binding : env.inst.funcs[16]? = some address)
    (closure : env.funcs[address]? = some
      (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ r : CopyResult, ∃ used : Nat, ∃ s' : StoreRecord, ∃ m' : Memory, ∃ w' : HostWorld, ∃ acts,
      copy src mark sourceFuel src base p = some r ∧
      BrowserRun b acts
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],world⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark base) r.root))],w'⟩ ∧
      CollectedState env (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base))
        (fuel-used) (steps+BitVec.ofNat 32 used) s' m' ∧
      1 ≤ used ∧ used ≤ 3*v.cells+1 ∧ base ≤ r.next ∧ r.next ≤ base+v.cells ∧ used=1+3*(r.next-base) ∧ PairlisStoreFrame s s' ∧ lengthMem m≤lengthMem m' ∧ ScanPreserves m m' 65536 ∧ EvaluationEffects world w' [] := by
  obtain ⟨r,used,s',f',m',w',acts,copied,body,post,bounds⟩ := collect_body_exact_ticks represented validSource valid
    fuel steps s m state sourceFuel depth budget space b world
  have called := browser_call_native_execution b s s' world w' caller f' env.inst 16 address
    [.i32,.i32] [.i32] [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body
    [.int32 (BitVec.ofNat 32 mark),.int32 (runtimeWord p)]
    [.int32 (runtimeWord (mapPtr (C.renumber mark base) r.root))] acts
    (by rw [same]; exact binding) (by rw [state.funcs]; exact closure) rfl rfl body
  refine ⟨r,used,s',m',w',[.internal,.internal] ++ acts ++ [.internal,.internal],copied,?_,post,bounds⟩
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called

/-- Full ACTUAL collect16 supplies a canonical original source cost with the SAME
exact native ticks. This preserves one car-first source result, not arbitrary
mixed-order source identities; complete evaluator representation remains open. -/
theorem collect_exact_source_cost {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    (represented : Represents src p v) (validSource : CopySourceValid src base) (valid : CopyPtrValid base p)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    (state : CopyRuntimeState env src src mark base base fuel steps s m)
    (budget : 3*v.cells+1≤fuel) (space : base+v.cells≤env.limit)
    (b : HostBindings) (caller : Frame) (same : caller.inst=env.inst) (world : HostWorld)
    (address : Nat) (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some
      (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ out next root used s' m' w' actions,
      AssemblyLisp.CarFirstHeapCollect mark src base p out next root ∧
      HeapCollectCost mark src base p out next root used ∧
      BrowserRun b actions
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],world⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      CollectedState env out next (fuel-used) (steps+BitVec.ofNat 32 used) s' m' ∧
      used=1+3*(next-mark) ∧ next≤mark+v.cells ∧ PairlisStoreFrame s s' ∧ lengthMem m≤lengthMem m' ∧ ScanPreserves m m' 65536 ∧ EvaluationEffects world w' [] := by
  obtain ⟨r,used,s',m',w',actions,copied,run,post,usedLower,usedUpper,lower,upper,ticks,frame,growth,bytes,effects⟩:=
    collect_exact_ticks represented validSource valid fuel steps s m state (v.depth+1) (by omega)
      budget space b caller same world address binding closure
  have source : AssemblyLisp.CarFirstHeapCollect mark src base p
      (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base))
      (mapPtr (C.renumber mark base) r.root) := .run represented copied
  obtain ⟨cost,costSpec⟩:=heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases source)
  have costTicks:=heap_collect_cost_ticks costSpec
  have sameCost : cost=used := by omega
  subst cost
  exact ⟨_,_,_,used,s',m',w',actions,source,costSpec,run,post,by omega,by omega,frame,growth,bytes,effects⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.collect_body_exact_ticks
#print axioms SectorLisp.WasmBridge.collect_exact_ticks
#print axioms SectorLisp.WasmBridge.collect_exact_source_cost
