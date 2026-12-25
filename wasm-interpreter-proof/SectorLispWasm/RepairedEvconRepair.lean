import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvconPrefix

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

namespace EvconRepair
/-- The repaired procedure removes only require15; all source field/recursion order remains. -/
def head : Wasm.Expr := [.getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.drop,
  .getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop]
theorem head_without_guard : head=evconHead.drop 4 := rfl
def body : Wasm.Expr := [.call 6]++head++evconTestCall++evconAfterTest
def bytes : ByteArray := ⟨#[79,1,4,127,16,6,32,0,16,10,33,2,32,0,16,11,26,32,2,16,10,33,3,32,2,16,11,26,32,3,32,1,16,22,33,4,32,0,16,10,33,2,32,0,16,11,33,5,32,4,69,4,64,65,8,16,3,32,5,32,1,16,18,15,11,65,7,16,3,32,2,16,11,16,10,32,1,16,22,11]⟩

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x,y with
  | .ok a,.ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a,.error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _,.error _ => .isFalse (by intro h; cases h)
  | .error _,.ok _ => .isFalse (by intro h; cases h)
theorem body_decoded : Wasm.Binary.complete (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    bytes.toByteSlice=.ok (#[ (4,ValueType.i32) ],body) := by decide +kernel
end EvconRepair

/-- Repaired closure binding alongside only the actually used reader/Eval/field functions.
No legacy evcon18 closure and no future callee execution is assumed. -/
structure EvconRepairRuntime extends AssocRuntime where
  evconAddress : Nat
  evconBinding : inst.funcs[18]?=some evconAddress
  evconClosure : funcs[evconAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32] EvconRepair.body)

/-- The repaired head executes all four actual field calls for EVERY represented source
fetch, including NIL clauses. It no longer needs the disproved non-NIL implication. -/
theorem evcon_repair_head_correct (env : EvconRepairRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory)
    (clauses environment clause rest test payload : Ptr)
    (state : ReadRuntimeState env.toReadRuntime st.data.next fuel finish steps cache pending scratch s m)
    (memory : EvalMemory st m) (node : AssemblyLisp.fetch st clauses=some (clause,rest))
    (found : AssemblyLisp.fetch st clause=some (test,payload)) :
    ReduceTrans (s,evconEntryFrame env.inst clauses environment,toEList EvconRepair.head)
      (s,evconTestFrame env.inst clauses environment clause test,[]) := by
  let f:=evconEntryFrame env.inst clauses environment
  let f2:=setLocalFrame f 2 (.int32 (runtimeWord clause))
  let f3:=setLocalFrame f2 3 (.int32 (runtimeWord test))
  have fields0:=memory.fields state f rfl node
  have car0:=binding_field_save s f (runtimeWord clauses) (runtimeWord clause) 0 10 2
    (by simp [f,evconEntryFrame]) (by simp [f,evconEntryFrame]) fields0.1
  have fields1:=memory.fields state f2 rfl node
  have drop0:=evcon_field_drop s f2 0 11 (runtimeWord clauses) (runtimeWord rest)
    (by simp [f2,f,setLocalFrame,evconEntryFrame]) fields1.2
  have fields2:=memory.fields state f2 rfl found
  have car1:=binding_field_save s f2 (runtimeWord clause) (runtimeWord test) 2 10 3
    (by simp [f2,f,setLocalFrame,evconEntryFrame]) (by simp [f2,f,setLocalFrame,evconEntryFrame]) fields2.1
  have fields3:=memory.fields state f3 rfl found
  have drop1:=evcon_field_drop s f3 2 11 (runtimeWord clause) (runtimeWord payload)
    (by simp [f3,f2,f,setLocalFrame,evconEntryFrame]) fields3.2
  have run:=(reduceTrans_append car0 (toEList [.getLocal 0,.call 11,.drop,.getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop])).trans
    ((reduceTrans_append drop0 (toEList [.getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop])).trans
    ((reduceTrans_append car1 (toEList [.getLocal 2,.call 11,.drop])).trans drop1))
  simpa only [ReduceTrans,ReduceTuple,EvconRepair.head,toEList,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,f3,f2,f,setLocalFrame,evconEntryFrame,evconTestFrame,
    List.set_cons_zero,List.set_cons_succ] using run


/-- Full actual native evcon18 entry/tick/fields without require15 to the predicate eval22 call.
Clause and payload are read now; later re-fetches are deliberately left in the continuation. -/
theorem evcon_repair_test_call_prefix (env : EvconRepairRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (clauses environment clause rest test payload : Ptr)
    (state : ReadRuntimeState env.toReadRuntime st.data.next fuel finish steps cache pending scratch s m)
    (memory : EvalMemory st m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (node : AssemblyLisp.fetch st clauses=some (clause,rest))
    (found : AssemblyLisp.fetch st clause=some (test,payload)) :
    ReduceTrans (s,caller,[const32 (runtimeWord clauses),const32 (runtimeWord environment),.basic (.call 18)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (evconTestFrame env.inst clauses environment clause test)
          [.label 1 [] ([const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]++toEList evconAfterTest)]]) := by
  let f:=evconEntryFrame env.inst clauses environment
  let ready:=evconTestFrame env.inst clauses environment clause test
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state positive caller instanceEq 18 env.evconAddress
    [.i32,.i32] [.i32,.i32,.i32,.i32] [.int32 (runtimeWord clauses),.int32 (runtimeWord environment)]
    (EvconRepair.head++evconTestCall++evconAfterTest) env.evconBinding env.evconClosure rfl
  have entered : ReduceTrans (s,caller,[const32 (runtimeWord clauses),const32 (runtimeWord environment),.basic (.call 18)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvconRepair.head++evconTestCall++evconAfterTest))]]) := by
    simpa [s1,f,vToEList,nZeros,evconEntryFrame,const32,Int.zero,bitzero] using native
  have head:=evcon_repair_head_correct env st (fuel-1) finish (steps+1) cache pending scratch s1 m
    clauses environment clause rest test payload (state.afterTick positive) memory node found
  have loadTest : ReduceTuple (s1,ready,toEList evconTestCall)
      (s1,ready,[const32 (runtimeWord test),.basic (.getLocal 1),.basic (.call 22)]) :=
    reduce_append (Reduce.getLocal (by simp [ready,evconTestFrame])) [.basic (.getLocal 1),.basic (.call 22)]
  have loadEnv : ReduceTuple (s1,ready,[const32 (runtimeWord test),.basic (.getLocal 1),.basic (.call 22)])
      (s1,ready,[const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,evconTestFrame])) [const32 (runtimeWord test)] [.basic (.call 22)] rfl
  have args : ReduceTrans (s1,ready,toEList evconTestCall)
      (s1,ready,[const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]) :=
    .tail (.tail .refl loadTest) loadEnv
  have body : ReduceTrans (s1,f,toEList (EvconRepair.head++evconTestCall++evconAfterTest))
      (s1,ready,[const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]++toEList evconAfterTest) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc,f,ready] using
      (reduceTrans_append head (toEList (evconTestCall++evconAfterTest))).trans
      (reduceTrans_append args (toEList evconAfterTest))
  exact entered.trans (reduceTrans_native_context body caller 1)

/-- Concrete evaluator contract for the repaired current procedure. Other evaluator
bodies remain unchanged; the legacy Evcon closure is not assumed in the current store. -/
structure CurrentEvaluatorRuntime extends EvaluatorRuntime where
  currentEvcon : evconCode=EvconRepair.body

def CurrentEvaluatorRuntime.toEvconRepairRuntime (env : CurrentEvaluatorRuntime) : EvconRepairRuntime :=
  { toAssocRuntime := env.toAssocRuntime
    evconAddress := env.evconAddress
    evconBinding := env.evconBinding
    evconClosure := by simpa only [env.currentEvcon] using env.evconClosure }

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvconRepair.body_decoded
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_repair_head_correct

#print axioms SectorLisp.WasmBridge.RepairedReader.EvconRepair.head_without_guard
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_repair_test_call_prefix
