import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.BindingBody
import SectorLispWasm.RepairedEvalRuntime
import SectorLispWasm.BindingCost

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual get_local/eqz/if sequence selects the native NIL early-return branch. -/
theorem pairlis_nil_check (s : StoreRecord) (f : Frame)
    (saved : f.locs[0]?=some (.int32 0)) :
    ReduceTrans (s,f,toEList (BindingBody.pairlisCheck))
      (s,f,[.basic (.block (.result none) (BindingBody.pairlisNil))]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) (BindingBody.pairlisNil) [])
  have read : ReduceTuple (s,f,toEList (BindingBody.pairlisCheck))
      (s,f,[const32 0,.basic (.testop .i32 .eqz),branch]) := by
    simpa only [ReduceTuple,BindingBody.pairlisCheck,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32,branch] using
      reduce_append (Reduce.getLocal saved) [.basic (.testop .i32 .eqz),branch]
  have test : ReduceTuple (s,f,[const32 0,.basic (.testop .i32 .eqz),branch])
      (s,f,[const32 1,branch]) := by
    have zero : wasmBool (Int.ieqz (0:I32))=(1:I32) := by decide +kernel
    have base : Reduce s f [const32 0,.basic (.testop .i32 .eqz)] s f [const32 1] := by
      simpa only [const32,zero] using (Reduce.simple (ReduceSimple.testopI32 (c:=0)) : Reduce s f _ s f _)
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append base [branch]
  have select : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) (BindingBody.pairlisNil))]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl read) test) select

/-- Actual NIL Pairlis hit20, environment load and early return, through both native labels. -/
theorem pairlis_nil_after_tick (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (value : I32) (address : Nat) (rest : List AdministrativeInstruction)
    (saved : f.locs[0]?=some (.int32 0)) (environment : f.locs[2]?=some (.int32 value))
    (binding : f.inst.funcs[3]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList BindingBody.pairlisCheck++rest)]],w⟩
      ⟨s,caller,[const32 value],hitWorld w 20⟩ := by
  obtain ⟨checkActions,check,_⟩:=browser_run_of_reduceTrans
    (reduceTrans_native_context (reduceTrans_append (pairlis_nil_check s f saved) rest) caller 1) b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) BindingBody.pairlisNil)]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList BindingBody.pairlisNil)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w address 20 binding closure
  have load : ReduceTuple (s,f,[.basic (.getLocal 2),.basic .return_])
      (s,f,[const32 value,.basic .return_]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal environment) [.basic .return_]
  have body : BrowserRun b (hitActions++[BrowserAction.internal]) ⟨s,f,toEList BindingBody.pairlisNil,w⟩
      ⟨s,f,[const32 value,.basic .return_],hitWorld w 20⟩ := by
    have run:=BrowserRun.tail (browser_run_append hit [.basic (.getLocal 2),.basic .return_]) (.internal load)
    simpa only [hitWorld,BindingBody.pairlisNil,toEList,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,appendBrowserConfig,const32] using run
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail check (.internal enter)) wrapped)
    (.internal (copy_atom_return s caller f value rest))⟩

/-- Concrete closures for environment lookup and extension. The recursive non-NIL paths
are recorded exactly here; their complete correctness is a separate remaining duty. -/
structure BindingRuntime extends EvalRuntime where
  assocAddress : Nat
  assocBinding : inst.funcs[13]?=some assocAddress
  assocClosure : funcs[assocAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32] BindingBody.assoc)
  pairlisAddress : Nat
  pairlisBinding : inst.funcs[14]?=some pairlisAddress
  pairlisClosure : funcs[pairlisAddress]?=some (.funcNative inst (.tf [.i32,.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32,.i32] BindingBody.pairlis)

/-- Complete native Pairlis NIL invocation implements the original source rule:
return the same environment, consume exactly one tick, perform no allocations or source I/O.
Only concrete state/closure/resource data is assumed, never a future callee execution. -/
theorem pairlis_nil_correct (env : BindingRuntime) (b : HostBindings) (st : AssemblyReader.ReaderState)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (scratch : Nat) (arguments environment : Ptr)
    (state : ReadRuntimeState env.toEvalRuntime.toReadRuntime st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch) s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) :
    AssemblyLisp.Pairlis st.eval.data (.atom 0) arguments environment st.eval.data environment ∧
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 0,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)],w⟩
      ⟨scanTickStore env.toEvalRuntime.toReadRuntime.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord environment)],hitWorld w 20⟩ ∧
    ReadRuntimeState env.toEvalRuntime.toReadRuntime st.eval.data.next (fuel-1) st.finish (steps+1)
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch)
      (scanTickStore env.toEvalRuntime.toReadRuntime.toScanRuntime s fuel steps) m := by
  refine ⟨.nil _ _ _,?_⟩
  let f : Frame:={inst:=env.inst,locs:=[.int32 0,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32,.i32,.i32]}
  have saved : f.locs[0]?=some (.int32 0) := by simp [f]
  have savedEnv : f.locs[2]?=some (.int32 (runtimeWord environment)) := by simp [f]
  have native:=read_native_tick_entry state positive caller instanceEq 14 env.pairlisAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32]
    [.int32 0,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (BindingBody.pairlisCheck++BindingBody.pairlisRest) env.pairlisBinding env.pairlisClosure rfl
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans native b w
  have state':=state.afterTick positive
  obtain ⟨suffixActions,suffix⟩:=pairlis_nil_after_tick b
    (scanTickStore env.toEvalRuntime.toReadRuntime.toScanRuntime s fuel steps) caller f w
    (runtimeWord environment) env.hitAddress (toEList BindingBody.pairlisRest) saved savedEnv env.hitBinding
    (by rw [state'.funcs]; exact env.hitClosure)
  refine ⟨entryActions++suffixActions,?_,state'⟩
  have full:=browser_run_trans entryRun suffix
  simpa only [f,vToEList,toEList,List.map_cons,List.map_nil,List.map_append,List.cons_append,
    List.nil_append,const32] using full

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_nil_check
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_nil_after_tick
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_nil_correct
