import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadConsComposition
import SectorLispWasm.CopyAtom
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Complete actual opening-token object29 path given its list30 mutual-induction duty.
The entry/tick, opening test, host hit, real nested call and early caller return are constructed. -/
theorem read_object_list_composition (env : ReadRuntime) (b : HostBindings)
    (s sFinal : StoreRecord) (caller : Frame) (m : Memory) (w wFinal : HostWorld)
    (count fuel finish scratch : Nat) (steps cache pending : I32) (result : Ptr)
    (state : ReadRuntimeState env count fuel finish steps cache pending (BitVec.ofNat 32 scratch) s m)
    (capacity : 65536≤lengthMem m) (stored : TokenStored m scratch [BitVec.ofNat 8 40])
    (address : scratch+1<4294967296) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (childActions : List BrowserAction)
    (child : BrowserRun b childActions
      ⟨scanTickStore env.toScanRuntime s fuel steps,readObjectFrame env 1,[.basic (.call 30)],hitWorld w 29⟩
      ⟨sFinal,readObjectFrame env 1,[const32 (SlispCompiler.Wasm.runtimeWord result)],wFinal⟩) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 1,.basic (.call 29)],w⟩
      ⟨sFinal,caller,[const32 (SlispCompiler.Wasm.runtimeWord result)],wFinal⟩ := by
  let f:=readObjectFrame env 1
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  obtain ⟨entry,state1⟩:=state.objectEntry positive caller instanceEq 1
  let context:=state1.internContext capacity
  have selected:=read_token_selection_refines s1 f m scratch [BitVec.ofNat 8 40] (BitVec.ofNat 8 40)
    context.scratchGlobal (by rfl) env.scratchBinding context.scratchLookup context.scratchValue
    env.memoryBinding context.memoryLookup stored (by simp) (by simp) (by omega) ReadBody.objectList []
  have check : ReduceTrans (s1,f,toEList ReadBody.objectCheck)
      (s1,f,[.basic (.block (.result none) ReadBody.objectList)]) := by
    simpa only [ReadBody.objectCheck,ite_true,extendedByte,BitVec.toNat_ofNat,
      BitVec.ofNat_eq_ofNat,show 40%2^8=40 from rfl] using selected
  let rest:=toEList ReadBody.objectAtom
  have selection : ReduceTrans (s1,f,toEList (ReadBody.objectCheck++ReadBody.objectAtom))
      (s1,f,[.basic (.block (.result none) ReadBody.objectList)]++rest) := by
    simpa only [toEList,List.map_append,rest] using reduceTrans_append check rest
  obtain ⟨selectionActions,selectionRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_native_context selection caller 1) b w
  have blockEntry : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) ReadBody.objectList)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList ReadBody.objectList)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 29 env.hitBinding
    (by rw [state1.funcs]; exact env.hitClosure)
  have body : BrowserRun b (hitActions++childActions) ⟨s1,f,toEList ReadBody.objectList,w⟩
      ⟨sFinal,f,[const32 (SlispCompiler.Wasm.runtimeWord result),.basic .return_],wFinal⟩ := by
    simpa only [ReadBody.objectList,toEList,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,appendBrowserConfig,const32,f,s1] using
      browser_run_trans (browser_run_append hit [.basic (.call 30),.basic .return_])
        (browser_run_append child [.basic .return_])
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have suffix:=BrowserRun.tail
    (browser_run_trans (BrowserRun.tail selectionRun (.internal blockEntry)) wrapped)
    (.internal (copy_atom_return sFinal caller f (SlispCompiler.Wasm.runtimeWord result) rest))
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  exact ⟨_,browser_run_trans entryRun suffix⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_object_list_composition
