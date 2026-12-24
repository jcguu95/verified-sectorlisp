import SectorLispWasm.DecodeGuard
import SectorLispWasm.CopyPointer
import SectorLispWasm.Globals

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler SlispCompiler.Wasm

/-- Encoded source cells satisfy the actual low-two-bit decoder check. -/
theorem source_cell_aligned (index : Nat) (bound : 32768+4*index < 4294967296) :
    runtimeWord (.cell index) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,runtimeWord_toNat (show Encodable (.cell index) from bound)]
  change (32768+4*index) &&& 3 = 0
  have mask := Nat.and_two_pow_sub_one_eq_mod (32768+4*index) 2
  change (32768+4*index) &&& 3 = (32768+4*index)%4 at mask
  rw [mask]
  omega

def addrIndex : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.binop .i32 (.i .sub),
  .const (.int32 2),.binop .i32 (.i (.shr .u)),.setLocal 1]
def addrBound : Wasm.Expr := [.getLocal 1,.getGlobal 1,.relop .i32 (.i (.lt .u)),
  .const (.int32 4),.getLocal 1,.call 5]
def addrResult : Wasm.Expr := [.const (.int32 65536),.getLocal 1,.const (.int32 8),
  .binop .i32 (.i .mul),.binop .i32 (.i .add)]

theorem addr_cell_exact : FieldBody.addrCell = [.getLocal 0,.call 8,.drop] ++ addrIndex ++ addrBound ++ addrResult := rfl
theorem addr_index_execution (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]? = some (.int32 p)) (locals : 1 < f.locs.length) :
    ReduceTrans (s,f,toEList addrIndex)
      (s,setLocalFrame f 1 (.int32 (copyIndex p)),[]) := by
  let sub : AdministrativeInstruction := .basic (.binop .i32 (.i .sub))
  let shr : AdministrativeInstruction := .basic (.binop .i32 (.i (.shr .u)))
  let put : AdministrativeInstruction := .basic (.setLocal 1)
  have h1 : ReduceTuple (s,f,toEList addrIndex)
      (s,f,[const32 p,const32 32768,sub,const32 2,shr,put]) := by
    simpa only [ReduceTuple,addrIndex,toEList,List.map_cons,List.map_nil,sub,shr,put,
      const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) [const32 32768,sub,const32 2,shr,put]
  have h2 : ReduceTuple (s,f,[const32 p,const32 32768,sub,const32 2,shr,put])
      (s,f,[const32 (p-32768),const32 2,shr,put]) := by
    simpa only [ReduceTuple,sub,List.cons_append,List.nil_append] using
      reduce_append (sub_step s f p 32768) [const32 2,shr,put]
  have h3 : ReduceTuple (s,f,[const32 (p-32768),const32 2,shr,put])
      (s,f,[const32 (copyIndex p),put]) := by
    simpa only [ReduceTuple,shr,List.cons_append,List.nil_append] using
      reduce_append (copy_index_shift s f p) [put]
  have h4 : ReduceTuple (s,f,[const32 (copyIndex p),put])
      (s,setLocalFrame f 1 (.int32 (copyIndex p)),[]) := Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

theorem addr_cell_check (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]? = some (.int32 p)) (cell : 32768 ≤ p.toNat) :
    ReduceTrans (s,f,toEList FieldBody.addrCheck) (s,f,[]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) FieldBody.addrAtom [])
  have h1 : ReduceTuple (s,f,toEList FieldBody.addrCheck)
      (s,f,[const32 p,const32 32768,cmp,branch]) := by
    simpa only [ReduceTuple,FieldBody.addrCheck,toEList,List.map_cons,List.map_nil,cmp,branch,const32,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = false := by
    change decide (p.toNat < 32768) = false
    simp only [show ¬p.toNat < 32768 by omega,decide_false]
  have h2 : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 0,branch]) := by
    have red : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    have zero : wasmBool false = (0 : I32) := by decide +kernel
    rw [comparison,zero] at red
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append red [branch]
  have h3 : ReduceTuple (s,f,[const32 0,branch])
      (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have empty : ReduceTrans (s,f,[.basic (.block (.result none) [])]) (s,f,[]) :=
    void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
  have prepared : ReduceTrans (s,f,toEList FieldBody.addrCheck)
      (s,f,[.basic (.block (.result none) [])]) := .tail (.tail (.tail .refl h1) h2) h3
  exact prepared.trans empty


/-- Actual local/global heap count guard and native require4, without a guard-result premise. -/
theorem addr_bound_execution (s : StoreRecord) (f : Frame) (index count : I32) (countAddress requireAddress : Nat)
    (saved : f.locs[1]? = some (.int32 index)) (globalBinding : f.inst.globs[1]? = some countAddress)
    (g : Global) (globalLookup : s.globals[countAddress]? = some g) (globalValue : g.val = .int32 count)
    (room : index.toNat < count.toNat) (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList addrBound) (s,f,[]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let rest : List AdministrativeInstruction := [const32 4,.basic (.getLocal 1),.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList addrBound)
      (s,f,[const32 index,.basic (.getGlobal 1),cmp] ++ rest) :=
    reduce_append (Reduce.getLocal saved) ([.basic (.getGlobal 1),cmp] ++ rest)
  have globalStep : Reduce s f [.basic (.getGlobal 1)] s f [const32 count] := by
    simpa only [globalValue,const32] using global_read_step s f 1 countAddress g globalBinding globalLookup
  have counted : ReduceTuple (s,f,[const32 index,.basic (.getGlobal 1),cmp] ++ rest)
      (s,f,[const32 index,const32 count,cmp] ++ rest) :=
    reduce_context globalStep [const32 index] ([cmp] ++ rest : List AdministrativeInstruction) rfl
  have comparison : appRelop (.i (.lt .u)) (.int32 index) (.int32 count) = true := by
    change decide (index.toNat < count.toNat) = true
    simp only [room,decide_true]
  have compare : ReduceTuple (s,f,[const32 index,const32 count,cmp] ++ rest)
      (s,f,[const32 1] ++ rest) := by
    have step : Reduce s f [const32 index,const32 count,cmp]
        s f [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 index) (.int32 count)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 index) (v2 := .int32 count)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step rest
  have detail : ReduceTuple (s,f,[const32 1] ++ rest)
      (s,f,[const32 1,const32 4,const32 index,.basic (.call 5)]) :=
    reduce_context (Reduce.getLocal saved) [const32 1,const32 4] [.basic (.call 5)] rfl
  have args := (.tail (.tail (.tail (.tail .refl read) counted) compare) detail :
    ReduceTrans (s,f,toEList addrBound) (s,f,[const32 1,const32 4,const32 index,.basic (.call 5)]))
  exact args.trans (require_call_execution s f f.inst requireAddress 1 4 index requireBinding requireClosure (by decide))

/-- The original final address computation returns the physical source-cell address. -/
theorem addr_result_execution (s : StoreRecord) (f : Frame) (index : Nat)
    (saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 index))) :
    ReduceTrans (s,f,toEList addrResult) (s,f,[const32 (BitVec.ofNat 32 (cellAddress index))]) := by
  let idx := BitVec.ofNat 32 index
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  have read : ReduceTuple (s,f,toEList addrResult) (s,f,[const32 65536,const32 idx,const32 8,mul,add]) :=
    reduce_context (Reduce.getLocal saved) [const32 65536] [const32 8,mul,add] rfl
  have multiply : ReduceTuple (s,f,[const32 65536,const32 idx,const32 8,mul,add])
      (s,f,[const32 65536,const32 (idx*8),add]) :=
    reduce_context (mul_step s f idx 8) [const32 65536] [add] rfl
  have sum : ReduceTuple (s,f,[const32 65536,const32 (idx*8),add])
      (s,f,[const32 (BitVec.ofNat 32 (cellAddress index))]) := by
    simpa only [idx,alloc_address_word,ReduceTuple] using add_step s f 65536 (idx*8)
  exact .tail (.tail (.tail .refl read) multiply) sum

/-- Concrete address/decoder/require and heap-count bindings, with no execution assumption. -/
structure AddrRuntime where
  inst : Instance
  funcs : List FunctionClosure
  decodeAddress : Nat
  requireAddress : Nat
  addrAddress : Nat
  countAddress : Nat
  decodeBinding : inst.funcs[8]? = some decodeAddress
  decodeClosure : funcs[decodeAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [] FieldBody.decode)
  requireBinding : inst.funcs[5]? = some requireAddress
  requireClosure : funcs[requireAddress]? = some (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  addrBinding : inst.funcs[9]? = some addrAddress
  addrClosure : funcs[addrAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.addr)
  countBinding : inst.globs[1]? = some countAddress

/-- Entire actual cell address body: false atom branch, native decode, index, count guard and result. -/
theorem addr_cell_body_correct (env : AddrRuntime) (s : StoreRecord) (f : Frame) (index count : Nat)
    (g : Global) (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 (runtimeWord (.cell index)))) (locals : 1 < f.locs.length)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (room : index < count) :
    ReduceTrans (s,f,toEList FieldBody.addr)
      (s,setLocalFrame f 1 (.int32 (BitVec.ofNat 32 index)),[const32 (BitVec.ofNat 32 (cellAddress index))]) := by
  let p := runtimeWord (.cell index)
  let ready := setLocalFrame f 1 (.int32 (BitVec.ofNat 32 index))
  have check := addr_cell_check s f p saved (copy_cell_tag index bound)
  have decodeRun := decode_call_correct s f env.inst p env.decodeAddress env.requireAddress
    (.inr (source_cell_aligned index bound)) (by rw [instEq]; exact env.decodeBinding)
    (by rw [funcs]; exact env.decodeClosure) env.requireBinding (by rw [funcs]; exact env.requireClosure)
  have get : ReduceTuple (s,f,toEList [.getLocal 0,.call 8,.drop])
      (s,f,[const32 p,.basic (.call 8),.basic .drop]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 8),.basic .drop]
  have decoded := reduceTrans_append decodeRun [.basic .drop]
  have decodePrefix : ReduceTrans (s,f,toEList [.getLocal 0,.call 8,.drop]) (s,f,[]) :=
    ((show ReduceTrans (s,f,toEList [.getLocal 0,.call 8,.drop])
      (s,f,[const32 p,.basic (.call 8),.basic .drop]) from .tail .refl get).trans decoded).tail
      (.simple (.drop (v := .int32 p)))
  have indexValue : copyIndex p = BitVec.ofNat 32 index := by
    apply BitVec.eq_of_toNat_eq
    rw [copy_index_source index bound]
    simp only [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have indexed := addr_index_execution s f p saved locals
  rw [indexValue] at indexed
  have savedIndex : ready.locs[1]? = some (.int32 (BitVec.ofNat 32 index)) := by
    simpa only [ready,setLocalFrame] using List.getElem?_set_self locals
  have guarded := addr_bound_execution s ready (BitVec.ofNat 32 index) (BitVec.ofNat 32 count)
    env.countAddress env.requireAddress savedIndex (by rw [show ready.inst=env.inst from instEq]; exact env.countBinding)
    g lookup value (by simp only [BitVec.toNat_ofNat]; omega)
    (by rw [show ready.inst=env.inst from instEq]; exact env.requireBinding)
    (by rw [funcs,show ready.inst=env.inst from instEq]; exact env.requireClosure)
  have result := addr_result_execution s ready index savedIndex
  have first := reduceTrans_append check (toEList FieldBody.addrCell)
  have second := reduceTrans_append decodePrefix (toEList (addrIndex ++ addrBound ++ addrResult))
  have third := reduceTrans_append indexed (toEList (addrBound ++ addrResult))
  have fourth := reduceTrans_append guarded (toEList addrResult)
  simpa only [ReduceTrans,ReduceTuple,FieldBody.addr,addr_cell_exact,toEList,List.map_append,List.nil_append,List.append_assoc,ready]
    using ((first.trans second).trans third).trans (fourth.trans result)

/-- Complete actual native address9 cell call and caller return. -/
theorem addr_cell_call_correct (env : AddrRuntime) (s : StoreRecord) (caller : Frame) (index count : Nat)
    (g : Global) (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (room : index < count) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.cell index)),.basic (.call 9)])
      (s,caller,[const32 (BitVec.ofNat 32 (cellAddress index))]) := by
  let entry : Frame := {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 (BitVec.ofNat 32 0)]}
  have body := addr_cell_body_correct env s entry index count g rfl funcs
    (by simp [entry]) (by simp [entry]) lookup value bound countFits room
  have called := call_native_execution s s caller (setLocalFrame entry 1 (.int32 (BitVec.ofNat 32 index)))
    env.inst 9 env.addrAddress [.i32] [.i32] [.i32] FieldBody.addr
    [.int32 (runtimeWord (.cell index))] [.int32 (BitVec.ofNat 32 (cellAddress index))]
    (by rw [instEq]; exact env.addrBinding) (by rw [funcs]; exact env.addrClosure) rfl rfl body
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.source_cell_aligned
#print axioms SectorLisp.WasmBridge.addr_cell_exact
#print axioms SectorLisp.WasmBridge.addr_index_execution
#print axioms SectorLisp.WasmBridge.addr_cell_check
#print axioms SectorLisp.WasmBridge.addr_bound_execution
#print axioms SectorLisp.WasmBridge.addr_result_execution
#print axioms SectorLisp.WasmBridge.addr_cell_body_correct
#print axioms SectorLisp.WasmBridge.addr_cell_call_correct
