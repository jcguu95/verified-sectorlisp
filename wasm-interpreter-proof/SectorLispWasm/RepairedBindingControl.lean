import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedAssocMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Load a saved argument, run the independently proved native field call, save its result. -/
theorem binding_field_save (s : StoreRecord) (f : Frame) (argument result : I32)
    (input index output : Nat) (saved : f.locs[input]?=some (.int32 argument))
    (locals : output<f.locs.length)
    (field : ReduceTrans (s,f,[const32 argument,.basic (.call index)]) (s,f,[const32 result])) :
    ReduceTrans (s,f,toEList [.getLocal input,.call index,.setLocal output])
      (s,setLocalFrame f output (.int32 result),[]) := by
  have read : ReduceTuple (s,f,toEList [.getLocal input,.call index,.setLocal output])
      (s,f,[const32 argument,.basic (.call index),.basic (.setLocal output)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call index),.basic (.setLocal output)]
  have run:=reduceTrans_append field [.basic (.setLocal output)]
  have save : ReduceTuple (s,f,[const32 result,.basic (.setLocal output)])
      (s,setLocalFrame f output (.int32 result),[]) := Reduce.setLocal rfl locals rfl
  exact ((FromMathlib.Relation.ReflTransGen.tail .refl read).trans run).tail save

/-- The original local/nonzero guard runs require5 and returns normally. -/
theorem binding_nonzero_guard (s : StoreRecord) (f : Frame) (argument code : I32)
    (input address : Nat) (saved : f.locs[input]?=some (.int32 argument)) (nonzero : argument≠0)
    (binding : f.inst.funcs[5]?=some address)
    (closure : s.funcs[address]?=some (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList [.getLocal input,.const (.int32 code),.const (.int32 0),.call 5]) (s,f,[]) := by
  have read : ReduceTuple (s,f,toEList [.getLocal input,.const (.int32 code),.const (.int32 0),.call 5])
      (s,f,[const32 argument,const32 code,const32 0,.basic (.call 5)]) :=
    reduce_append (Reduce.getLocal saved) [const32 code,const32 0,.basic (.call 5)]
  exact (FromMathlib.Relation.ReflTransGen.tail .refl read).trans (require_call_execution s f f.inst address argument code 0 binding closure nonzero)

/-- Unsigned ge_u tag comparison is computed from the encoded cell, then require5 succeeds. -/
theorem binding_cell_guard (s : StoreRecord) (f : Frame) (index input address : Nat) (code : I32)
    (saved : f.locs[input]?=some (.int32 (runtimeWord (.cell index))))
    (encoded : Encodable (.cell index)) (binding : f.inst.funcs[5]?=some address)
    (closure : s.funcs[address]?=some (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList [.getLocal input,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
      .const (.int32 code),.const (.int32 0),.call 5]) (s,f,[]) := by
  let p:=runtimeWord (.cell index)
  let cmp : AdministrativeInstruction:=.basic (.relop .i32 (.i (.ge .u)))
  let rest : List AdministrativeInstruction:=[const32 code,const32 0,.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList [.getLocal input,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
      .const (.int32 code),.const (.int32 0),.call 5]) (s,f,[const32 p,const32 32768,cmp]++rest) :=
    reduce_append (Reduce.getLocal saved) ([const32 32768,cmp]++rest)
  have comparison : appRelop (.i (.ge .u)) (.int32 p) (.int32 32768)=true := by
    change !(decide (p.toNat<32768))=true
    simp only [show ¬p.toNat<32768 by have h : 32768≤p.toNat :=copy_cell_tag index encoded; omega,decide_false]
    decide +kernel
  have compare : ReduceTuple (s,f,[const32 p,const32 32768,cmp]++rest) (s,f,[const32 1]++rest) := by
    have step : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.ge .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1:=.int32 p) (v2:=.int32 32768) (t:=.i32) (op:=.i (.ge .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step rest
  exact (FromMathlib.Relation.ReflTransGen.tail (FromMathlib.Relation.ReflTransGen.tail .refl read) compare).trans
    (require_call_execution s f f.inst address 1 code 0 binding closure (by decide))

def assocEnvCheck : Wasm.Expr := [.getLocal 1,.const (.int32 10),.const (.int32 0),.call 5,
  .getLocal 1,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.const (.int32 11),.const (.int32 0),.call 5]
def assocEnvFields : Wasm.Expr := [.getLocal 1,.call 10,.setLocal 2,.getLocal 1,.call 11,.setLocal 3]
def assocBindingCheck : Wasm.Expr := [.getLocal 2,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
  .const (.int32 12),.const (.int32 0),.call 5]
def assocBindingFields : Wasm.Expr := [.getLocal 2,.call 10,.setLocal 4,.getLocal 2,.call 11,.setLocal 5]
def assocSelection : Wasm.Expr := [.getLocal 4,.getLocal 0,.relop .i32 (.i .eq),
  .if_ (.result none) BindingBody.assocHit []]
def assocMiss : Wasm.Expr := [.const (.int32 19),.call 3,.getLocal 0,.getLocal 3,.call 13]
def assocPrefix : Wasm.Expr := assocEnvCheck++assocEnvFields++assocBindingCheck++assocBindingFields

theorem assoc_rest_exact : BindingBody.assocRest=assocPrefix++assocSelection++assocMiss := rfl

def assocEntryFrame (inst : Instance) (key environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord key),.int32 (runtimeWord environment),.int32 0,.int32 0,.int32 0,.int32 0]}
def assocFieldsFrame (inst : Instance) (key environment binding tail other value : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord key),.int32 (runtimeWord environment),.int32 (runtimeWord binding),
    .int32 (runtimeWord tail),.int32 (runtimeWord other),.int32 (runtimeWord value)]}

/-- Successful source fetches construct all native guards and four complete field calls.
No callee-success premise is supplied; both fetches use the same unchanged represented heap. -/
theorem assoc_prefix_correct (env : AssocRuntime) (heap : Heap) (count fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory)
    (key environment binding tail other value : Ptr)
    (state : ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m)
    (memory : AssocMemory heap count m)
    (envFetch : Lisp.fetch heap environment=some (binding,tail))
    (bindingFetch : Lisp.fetch heap binding=some (other,value)) :
    ReduceTrans (s,assocEntryFrame env.inst key environment,toEList assocPrefix)
      (s,assocFieldsFrame env.inst key environment binding tail other value,[]) := by
  obtain ⟨envIndex,envEq,envFound,envRoom,envEncoded,hbinding,htail⟩:=memory.fetch_cell envFetch
  obtain ⟨bindingIndex,bindingEq,bindingFound,bindingRoom,bindingEncoded,hother,hvalue⟩:=memory.fetch_cell bindingFetch
  let f:=assocEntryFrame env.inst key environment
  let f2:=setLocalFrame f 2 (.int32 (runtimeWord binding))
  let f3:=setLocalFrame f2 3 (.int32 (runtimeWord tail))
  let f4:=setLocalFrame f3 4 (.int32 (runtimeWord other))
  let f5:=setLocalFrame f4 5 (.int32 (runtimeWord value))
  have requireClosure (frame : Frame) (same : frame.inst=env.inst) :
      s.funcs[env.requireAddress]?=some (.funcNative frame.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody) := by
    rw [same,state.funcs]; exact env.requireClosure
  have requireBinding (frame : Frame) (same : frame.inst=env.inst) :
      frame.inst.funcs[5]?=some env.requireAddress := by rw [same]; exact env.requireBinding
  have saved1 : f.locs[1]?=some (.int32 (runtimeWord environment)) := by simp [f,assocEntryFrame]
  have nonzero : runtimeWord environment≠0 := by rw [envEq]; exact assoc_cell_nonzero envIndex (by simpa only [envEq] using envEncoded)
  have guard0:=binding_nonzero_guard s f (runtimeWord environment) 10 1 env.requireAddress saved1 nonzero
    (requireBinding f rfl) (requireClosure f rfl)
  have guard1:=binding_cell_guard s f envIndex 1 env.requireAddress 11 (by simpa only [envEq] using saved1)
    (by simpa only [envEq] using envEncoded) (requireBinding f rfl) (requireClosure f rfl)
  have guards : ReduceTrans (s,f,toEList assocEnvCheck) (s,f,[]) := by
    simpa only [ReduceTrans,ReduceTuple,List.cons_append,List.nil_append,List.append_assoc,assocEnvCheck,toEList,List.map_cons,List.map_nil,List.map_append,List.nil_append] using
      (reduceTrans_append guard0 (toEList [.getLocal 1,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
        .const (.int32 11),.const (.int32 0),.call 5])).trans guard1
  have fields0:=memory.fields state f rfl envFetch
  have car0:=binding_field_save s f (runtimeWord environment) (runtimeWord binding) 1 10 2 saved1
    (by simp [f,assocEntryFrame]) fields0.1
  have saved1f2 : f2.locs[1]?=some (.int32 (runtimeWord environment)) := by
    simpa only [f2,setLocalFrame_other _ 2 1 _ (by decide)] using saved1
  have fields1:=memory.fields state f2 rfl envFetch
  have cdr0:=binding_field_save s f2 (runtimeWord environment) (runtimeWord tail) 1 11 3 saved1f2
    (by simp [f2,f,setLocalFrame,assocEntryFrame]) fields1.2
  have envFields : ReduceTrans (s,f,toEList assocEnvFields) (s,f3,[]) := by
    simpa only [ReduceTrans,ReduceTuple,List.cons_append,List.nil_append,List.append_assoc,assocEnvFields,toEList,List.map_cons,List.map_nil,List.map_append,List.nil_append,f2,f3] using
      (reduceTrans_append car0 (toEList [.getLocal 1,.call 11,.setLocal 3])).trans cdr0
  have saved2 : f3.locs[2]?=some (.int32 (runtimeWord binding)) := by
    simp [f3,f2,f,setLocalFrame,assocEntryFrame]
  have guard2:=binding_cell_guard s f3 bindingIndex 2 env.requireAddress 12
    (by simpa only [bindingEq] using saved2) (by simpa only [bindingEq] using bindingEncoded) (requireBinding f3 rfl) (requireClosure f3 rfl)
  have fields2:=memory.fields state f3 rfl bindingFetch
  have car1:=binding_field_save s f3 (runtimeWord binding) (runtimeWord other) 2 10 4 saved2
    (by simp [f3,f2,f,setLocalFrame,assocEntryFrame]) fields2.1
  have saved2f4 : f4.locs[2]?=some (.int32 (runtimeWord binding)) := by
    simpa only [f4,setLocalFrame_other _ 4 2 _ (by decide)] using saved2
  have fields3:=memory.fields state f4 rfl bindingFetch
  have cdr1:=binding_field_save s f4 (runtimeWord binding) (runtimeWord value) 2 11 5 saved2f4
    (by simp [f4,f3,f2,f,setLocalFrame,assocEntryFrame]) fields3.2
  have bindingFields : ReduceTrans (s,f3,toEList assocBindingFields) (s,f5,[]) := by
    simpa only [ReduceTrans,ReduceTuple,List.cons_append,List.nil_append,List.append_assoc,assocBindingFields,toEList,List.map_cons,List.map_nil,List.map_append,List.nil_append,f4,f5] using
      (reduceTrans_append car1 (toEList [.getLocal 2,.call 11,.setLocal 5])).trans cdr1
  have all:=((reduceTrans_append guards (toEList (assocEnvFields++assocBindingCheck++assocBindingFields))).trans
    (reduceTrans_append envFields (toEList (assocBindingCheck++assocBindingFields)))).trans
    ((reduceTrans_append guard2 (toEList assocBindingFields)).trans bindingFields)
  simpa only [ReduceTrans,ReduceTuple,List.cons_append,List.nil_append,List.append_assoc,assocPrefix,toEList,List.map_append,List.nil_append,f,f2,f3,f4,f5,setLocalFrame,
    assocEntryFrame,assocFieldsFrame,List.set_cons_zero,List.set_cons_succ] using all

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.binding_field_save
#print axioms SectorLisp.WasmBridge.RepairedReader.binding_nonzero_guard
#print axioms SectorLisp.WasmBridge.RepairedReader.binding_cell_guard
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_prefix_correct
