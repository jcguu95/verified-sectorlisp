import SectorLispWasm.ListRuntime

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def listFields (f : Frame) (head tail : Ptr) : Frame :=
  setLocalFrame (setLocalFrame f 3 (.int32 (runtimeWord head))) 4 (.int32 (runtimeWord tail))
def listLoadPrefix : Wasm.Expr := [.call 6,.getLocal 0,.call 10,.setLocal 3,.getLocal 0,.call 11,.setLocal 4]
def listAfterFields : Wasm.Expr := PrintBody.list.drop 7

theorem list_prefix_exact : PrintBody.list = listLoadPrefix ++ listAfterFields := rfl

/-- Real native CAR/CDR calls and saved locals, before any head output or recursion. -/
theorem list_fields_execution (env : ListRuntime) (s : StoreRecord) (f : Frame) (m : Memory)
    (heap : Heap) (index count fuel : Nat) (steps : I32) (head tail : Ptr)
    (state : ListRuntimeState env count fuel steps s m) (instEq : f.inst = env.inst)
    (saved : f.locs[0]? = some (.int32 (runtimeWord (.cell index)))) (locals : 4 < f.locs.length)
    (positive : 0 < fuel) (stored : HeapStored heap count (memoryView m.data))
    (found : heap index = some (head,tail)) (allocated : index < count)
    (bound : 32768+4*index < 4294967296) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+8 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList listLoadPrefix)
      (printTickStore env.toPrintRuntime s fuel steps,listFields f head tail,[]) ∧
    ListRuntimeState env count (fuel-1) (steps+1) (printTickStore env.toPrintRuntime s fuel steps) m := by
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  let ready := setLocalFrame f 3 (.int32 (runtimeWord head))
  let carCode : Wasm.Expr := [.getLocal 0,.call 10,.setLocal 3]
  let cdrCode : Wasm.Expr := [.getLocal 0,.call 11,.setLocal 4]
  obtain ⟨tick,_⟩ := state.toPrintRuntimeState.tickExecution positive f instEq
  have state1 : ListRuntimeState env count (fuel-1) (steps+1) s1 m := state.afterTick positive
  have carRun := (field_cell_refines env.toFieldRuntime s1 f m heap index count head tail
    {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)} instEq state1.funcs
    state1.countLookup rfl bound state1.countFits allocated state1.memory fits capacity stored found).1
  have readCar : ReduceTuple (s1,f,toEList carCode)
      (s1,f,[const32 (runtimeWord (.cell index)),.basic (.call 10),.basic (.setLocal 3)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 10),.basic (.setLocal 3)]
  have carRest := reduceTrans_append carRun [.basic (.setLocal 3)]
  have setHead : ReduceTuple (s1,f,[const32 (runtimeWord head),.basic (.setLocal 3)]) (s1,ready,[]) :=
    Reduce.setLocal rfl (by omega) rfl
  have carPath := ((show ReduceTrans (s1,f,toEList carCode)
    (s1,f,[const32 (runtimeWord (.cell index)),.basic (.call 10),.basic (.setLocal 3)]) from .tail .refl readCar).trans carRest).tail setHead
  have savedP : ready.locs[0]? = some (.int32 (runtimeWord (.cell index))) := by
    simpa only [ready,setLocalFrame_other f 3 0 (.int32 (runtimeWord head)) (by decide)] using saved
  have cdrRun := (field_cell_refines env.toFieldRuntime s1 ready m heap index count head tail
    {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)} instEq state1.funcs
    state1.countLookup rfl bound state1.countFits allocated state1.memory fits capacity stored found).2
  have readCdr : ReduceTuple (s1,ready,toEList cdrCode)
      (s1,ready,[const32 (runtimeWord (.cell index)),.basic (.call 11),.basic (.setLocal 4)]) :=
    reduce_append (Reduce.getLocal savedP) [.basic (.call 11),.basic (.setLocal 4)]
  have cdrRest := reduceTrans_append cdrRun [.basic (.setLocal 4)]
  have setTail : ReduceTuple (s1,ready,[const32 (runtimeWord tail),.basic (.setLocal 4)])
      (s1,listFields f head tail,[]) :=
    Reduce.setLocal rfl (by simpa only [ready,setLocalFrame,List.length_set] using locals) rfl
  have cdrPath := ((show ReduceTrans (s1,ready,toEList cdrCode)
    (s1,ready,[const32 (runtimeWord (.cell index)),.basic (.call 11),.basic (.setLocal 4)]) from .tail .refl readCdr).trans cdrRest).tail setTail
  have tickRest := reduceTrans_append tick (toEList (carCode ++ cdrCode))
  have carWithCdr := reduceTrans_append carPath (toEList cdrCode)
  refine ⟨?_,state1⟩
  simpa only [ReduceTrans,ReduceTuple,listLoadPrefix,toEList,List.map_append,List.map_cons,List.map_nil,
    List.nil_append,List.cons_append,carCode,cdrCode,List.append_assoc,s1] using (tickRest.trans carWithCdr).trans cdrPath

/-- Native list35 entry and prefix use the real3parameter/3zero-local frame. -/
theorem list_native_prefix (env : ListRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (heap : Heap) (index count fuel : Nat) (steps marker registers : I32) (head tail : Ptr)
    (state : ListRuntimeState env count fuel steps s m) (instEq : caller.inst = env.inst)
    (positive : 0 < fuel) (stored : HeapStored heap count (memoryView m.data))
    (found : heap index = some (head,tail)) (allocated : index < count)
    (bound : 32768+4*index < 4294967296) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+8 ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.cell index)),const32 marker,const32 registers,.basic (.call 35)])
      (printTickStore env.toPrintRuntime s fuel steps,caller,[.local 1
        (listFields {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 marker,.int32 registers,
          .int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0)]} head tail)
        [.label 1 [] (toEList listAfterFields)]]) := by
  let args : List Wasm.Value := [.int32 (runtimeWord (.cell index)),.int32 marker,.int32 registers]
  let entry : Frame := {inst := env.inst,locs := args ++ nZeros [.i32,.i32,.i32]}
  have call : ReduceTuple (s,caller,[const32 (runtimeWord (.cell index)),const32 marker,const32 registers,.basic (.call 35)])
      (s,caller,[const32 (runtimeWord (.cell index)),const32 marker,const32 registers,.invoke env.listAddress]) :=
    reduce_context (Reduce.call (by rw [instEq]; exact env.listBinding))
      [const32 (runtimeWord (.cell index)),const32 marker,const32 registers] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 (runtimeWord (.cell index)),const32 marker,const32 registers,.invoke env.listAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.list)]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32] PrintBody.list)
      [.i32,.i32,.i32] [.i32,.i32,.i32] args 3 3 (nZeros [.i32,.i32,.i32]) env.inst
      (by rw [state.funcs]; exact env.listClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨fields,_⟩ := list_fields_execution env s entry m heap index count fuel steps head tail state rfl
    (by simp [entry,args]) (by simp [entry,args,nZeros]) positive stored found allocated bound fits capacity
  have nested := reduceTrans_native_context (reduceTrans_append fields (toEList listAfterFields)) caller 1
  have entered := (.tail (.tail .refl call) invoke : ReduceTrans
    (s,caller,[const32 (runtimeWord (.cell index)),const32 marker,const32 registers,.basic (.call 35)])
    (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.list)]]))
  have nested' : ReduceTrans (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.list)]])
      (printTickStore env.toPrintRuntime s fuel steps,caller,[.local 1
        (listFields {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 marker,.int32 registers,
          .int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0)]} head tail)
        [.label 1 [] (toEList listAfterFields)]]) := by
    simpa only [list_prefix_exact,toEList,List.map_append,List.nil_append,entry,args,nZeros,bitzero,Int.zero,
      List.map_cons,List.map_nil,List.cons_append] using nested
  exact entered.trans nested'

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_prefix_exact
#print axioms SectorLisp.WasmBridge.list_fields_execution
#print axioms SectorLisp.WasmBridge.list_native_prefix
