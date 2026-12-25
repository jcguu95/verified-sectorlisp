import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.EvconGuardAudit

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def evconGuard : Wasm.Expr := [.getLocal 0,.const (.int32 15),.const (.int32 0),.call 5]
def evconHead : Wasm.Expr := evconGuard++[.getLocal 0,.call 10,.setLocal 2,
  .getLocal 0,.call 11,.drop,.getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop]
def evconTestCall : Wasm.Expr := [.getLocal 3,.getLocal 1,.call 22]
def evconAfterTest : Wasm.Expr := EvalCallBody.evcon.drop 20

def evconEntryFrame (inst : Instance) (clauses environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord clauses),.int32 (runtimeWord environment),.int32 0,.int32 0,.int32 0,.int32 0]}
def evconTestFrame (inst : Instance) (clauses environment clause test : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord clauses),.int32 (runtimeWord environment),.int32 (runtimeWord clause),
    .int32 (runtimeWord test),.int32 0,.int32 0]}

theorem evcon_head_exact : EvalCallBody.evcon=[.call 6]++evconHead++evconTestCall++evconAfterTest := rfl

/-- Complete actual read-and-discard field call, including callee execution and drop. -/
theorem evcon_field_drop (s : StoreRecord) (f : Frame) (slot index : Nat) (argument value : I32)
    (saved : f.locs[slot]?=some (.int32 argument))
    (field : ReduceTrans (s,f,[const32 argument,.basic (.call index)]) (s,f,[const32 value])) :
    ReduceTrans (s,f,toEList [.getLocal slot,.call index,.drop]) (s,f,[]) := by
  have read : ReduceTuple (s,f,toEList [.getLocal slot,.call index,.drop])
      (s,f,[const32 argument,.basic (.call index),.basic .drop]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call index),.basic .drop]
  have drop : ReduceTuple (s,f,[const32 value,.basic .drop]) (s,f,[]) := .simple .drop
  exact ((FromMathlib.Relation.ReflTransGen.tail .refl read).trans (reduceTrans_append field [.basic .drop])).tail drop

/-- The real guard and four original field calls save only clause/test. The non-NIL
input is an explicit unresolved reachable-state duty, not inferred from finite Evcon. -/
theorem evcon_head_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (clauses environment clause rest test payload : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (nonzero : clauses≠.atom 0)
    (node : AssemblyLisp.fetch st clauses=some (clause,rest))
    (found : AssemblyLisp.fetch st clause=some (test,payload)) :
    ReduceTrans (s,evconEntryFrame env.inst clauses environment,toEList evconHead)
      (s,evconTestFrame env.inst clauses environment clause test,[]) := by
  let f:=evconEntryFrame env.inst clauses environment
  let f2:=setLocalFrame f 2 (.int32 (runtimeWord clause))
  let f3:=setLocalFrame f2 3 (.int32 (runtimeWord test))
  have clausesEncoded:=memory.fetch_encoded node
  have nonzeroWord : runtimeWord clauses≠0 := by
    intro equal
    have zero : runtimeWord (.atom 0)=0 := rfl
    exact nonzero (runtimeWord_injective clausesEncoded.1 (by change 0<32768; decide) (equal.trans zero.symm))
  have load : ReduceTuple (s,f,toEList evconGuard)
      (s,f,[const32 (runtimeWord clauses),const32 15,const32 0,.basic (.call 5)]) :=
    reduce_append (Reduce.getLocal (by simp [f,evconEntryFrame])) [const32 15,const32 0,.basic (.call 5)]
  have required:=require_call_execution s f env.inst env.requireAddress (runtimeWord clauses) 15 0
    (by simp [f,evconEntryFrame]; exact env.requireBinding) (by rw [state.funcs]; exact env.requireClosure) nonzeroWord
  have guard : ReduceTrans (s,f,toEList evconGuard) (s,f,[]) :=
    (FromMathlib.Relation.ReflTransGen.tail .refl load).trans required
  have fields0:=memory.fields state.toReadRuntimeState f rfl node
  have car0:=binding_field_save s f (runtimeWord clauses) (runtimeWord clause) 0 10 2
    (by simp [f,evconEntryFrame]) (by simp [f,evconEntryFrame]) fields0.1
  have fields1:=memory.fields state.toReadRuntimeState f2 rfl node
  have drop0:=evcon_field_drop s f2 0 11 (runtimeWord clauses) (runtimeWord rest)
    (by simp [f2,f,setLocalFrame,evconEntryFrame]) fields1.2
  have fields2:=memory.fields state.toReadRuntimeState f2 rfl found
  have car1:=binding_field_save s f2 (runtimeWord clause) (runtimeWord test) 2 10 3
    (by simp [f2,f,setLocalFrame,evconEntryFrame]) (by simp [f2,f,setLocalFrame,evconEntryFrame]) fields2.1
  have fields3:=memory.fields state.toReadRuntimeState f3 rfl found
  have drop1:=evcon_field_drop s f3 2 11 (runtimeWord clause) (runtimeWord payload)
    (by simp [f3,f2,f,setLocalFrame,evconEntryFrame]) fields3.2
  have run:=(reduceTrans_append guard (toEList [.getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.drop,
      .getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop])).trans
    ((reduceTrans_append car0 (toEList [.getLocal 0,.call 11,.drop,.getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop])).trans
    ((reduceTrans_append drop0 (toEList [.getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop])).trans
    ((reduceTrans_append car1 (toEList [.getLocal 2,.call 11,.drop])).trans drop1)))
  simpa only [ReduceTrans,ReduceTuple,evconHead,toEList,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,f3,f2,f,setLocalFrame,evconEntryFrame,evconTestFrame,
    List.set_cons_zero,List.set_cons_succ] using run

/-- Full actual native evcon18 entry/tick/guard/fields to the predicate eval22 call.
Clause and payload are read now; later re-fetches are deliberately left in the continuation. -/
theorem evcon_test_call_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (clauses environment clause rest test payload : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (nonzero : clauses≠.atom 0) (node : AssemblyLisp.fetch st clauses=some (clause,rest))
    (found : AssemblyLisp.fetch st clause=some (test,payload))
    (codeEq : env.evconCode=EvalCallBody.evcon) :
    ReduceTrans (s,caller,[const32 (runtimeWord clauses),const32 (runtimeWord environment),.basic (.call 18)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (evconTestFrame env.inst clauses environment clause test)
          [.label 1 [] ([const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]++toEList evconAfterTest)]]) := by
  let f:=evconEntryFrame env.inst clauses environment
  let ready:=evconTestFrame env.inst clauses environment clause test
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 18 env.evconAddress
    [.i32,.i32] [.i32,.i32,.i32,.i32] [.int32 (runtimeWord clauses),.int32 (runtimeWord environment)]
    (evconHead++evconTestCall++evconAfterTest) env.evconBinding (by simpa only [codeEq,evcon_head_exact,List.append_assoc] using env.evconClosure) rfl
  have entered : ReduceTrans (s,caller,[const32 (runtimeWord clauses),const32 (runtimeWord environment),.basic (.call 18)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (evconHead++evconTestCall++evconAfterTest))]]) := by
    simpa [s1,f,vToEList,nZeros,evconEntryFrame,const32,Int.zero,bitzero] using native
  have head:=evcon_head_correct env st (fuel-1) finish (steps+1) cache pending scratch hits s1 m
    clauses environment clause rest test payload (state.afterTick positive) memory nonzero node found
  have loadTest : ReduceTuple (s1,ready,toEList evconTestCall)
      (s1,ready,[const32 (runtimeWord test),.basic (.getLocal 1),.basic (.call 22)]) :=
    reduce_append (Reduce.getLocal (by simp [ready,evconTestFrame])) [.basic (.getLocal 1),.basic (.call 22)]
  have loadEnv : ReduceTuple (s1,ready,[const32 (runtimeWord test),.basic (.getLocal 1),.basic (.call 22)])
      (s1,ready,[const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,evconTestFrame])) [const32 (runtimeWord test)] [.basic (.call 22)] rfl
  have args : ReduceTrans (s1,ready,toEList evconTestCall)
      (s1,ready,[const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]) :=
    .tail (.tail .refl loadTest) loadEnv
  have body : ReduceTrans (s1,f,toEList (evconHead++evconTestCall++evconAfterTest))
      (s1,ready,[const32 (runtimeWord test),const32 (runtimeWord environment),.basic (.call 22)]++toEList evconAfterTest) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc,f,ready] using
      (reduceTrans_append head (toEList (evconTestCall++evconAfterTest))).trans
      (reduceTrans_append args (toEList evconAfterTest))
  exact entered.trans (reduceTrans_native_context body caller 1)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_head_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_field_drop
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_head_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_test_call_prefix
