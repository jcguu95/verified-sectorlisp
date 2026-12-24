import SectorLispWasm.AddrCell
import SectorLispWasm.HalfMemory

namespace SectorLisp.WasmBridge
open Wasm

def addrAtomGuard : Wasm.Expr := [.getLocal 0,.const (.int32 3),.binop .i32 (.i .add),
  .const (.int32 32768),.relop .i32 (.i (.lt .u)),.const (.int32 5),.getLocal 0,.call 5]
def addrAtomFields : Wasm.Expr := [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,0⟩,.call 8,.drop,
  .getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,2⟩,.call 8,.drop,.getLocal 0,.return_]
theorem addr_atom_exact : FieldBody.addrAtom = addrAtomGuard ++ addrAtomFields := rfl
theorem addr_atom_check (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]? = some (.int32 p)) (atom : p.toNat < 32768) :
    ReduceTrans (s,f,toEList FieldBody.addrCheck)
      (s,f,[.basic (.block (.result none) FieldBody.addrAtom)]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) FieldBody.addrAtom [])
  have h1 : ReduceTuple (s,f,toEList FieldBody.addrCheck) (s,f,[const32 p,const32 32768,cmp,branch]) := by
    simpa only [ReduceTuple,FieldBody.addrCheck,toEList,List.map_cons,List.map_nil,cmp,branch,const32,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = true := by
    change decide (p.toNat < 32768) = true
    simp only [atom,decide_true]
  have h2 : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 1,branch]) := by
    have base : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    have one : wasmBool true = (1 : I32) := by decide +kernel
    rw [comparison,one] at base
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append base [branch]
  have h3 : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) FieldBody.addrAtom)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl h1) h2) h3


/-- Original atom p+3 bound and successful native require5, before its two field validations. -/
theorem addr_atom_guard (env : AddrRuntime) (s : StoreRecord) (f : Frame) (p : I32)
    (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 p)) (room : p.toNat+3 < 32768) :
    ReduceTrans (s,f,toEList addrAtomGuard) (s,f,[]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let rest : List AdministrativeInstruction := [const32 5,.basic (.getLocal 0),.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList addrAtomGuard)
      (s,f,[const32 p,const32 3,add,const32 32768,cmp] ++ rest) :=
    reduce_append (Reduce.getLocal saved) ([const32 3,add,const32 32768,cmp] ++ rest)
  have increment : ReduceTuple (s,f,[const32 p,const32 3,add,const32 32768,cmp] ++ rest)
      (s,f,[const32 (p+3),const32 32768,cmp] ++ rest) :=
    reduce_append (add_step s f p 3) ([const32 32768,cmp] ++ rest : List AdministrativeInstruction)
  have actual : (p+3).toNat = p.toNat+3 := by
    rw [BitVec.toNat_add]
    change (p.toNat+3)%4294967296 = p.toNat+3
    exact Nat.mod_eq_of_lt (by omega)
  have comparison : appRelop (.i (.lt .u)) (.int32 (p+3)) (.int32 32768) = true := by
    change decide ((p+3).toNat < 32768) = true
    simp only [actual,room,decide_true]
  have compare : ReduceTuple (s,f,[const32 (p+3),const32 32768,cmp] ++ rest)
      (s,f,[const32 1] ++ rest) := by
    have step : Reduce s f [const32 (p+3),const32 32768,cmp]
        s f [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 (p+3)) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 (p+3)) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step rest
  have detail : ReduceTuple (s,f,[const32 1] ++ rest)
      (s,f,[const32 1,const32 5,const32 p,.basic (.call 5)]) :=
    reduce_context (Reduce.getLocal saved) [const32 1,const32 5] [.basic (.call 5)] rfl
  have args := (.tail (.tail (.tail (.tail .refl read) increment) compare) detail :
    ReduceTrans (s,f,toEList addrAtomGuard) (s,f,[const32 1,const32 5,const32 p,.basic (.call 5)]))
  exact args.trans (require_call_execution s f env.inst env.requireAddress 1 5 p
    (by rw [instEq]; exact env.requireBinding) (by rw [funcs]; exact env.requireClosure) (by decide))

/-- Actual load16_u, native decoder8 and drop for one atomic field. -/
theorem addr_atomic_field (env : AddrRuntime) (s : StoreRecord) (f : Frame) (m : Memory) (p : I32) (off : Nat)
    (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs) (saved : f.locs[0]? = some (.int32 p))
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (capacity : p.toNat+off+2 ≤ lengthMem m)
    (valid : (halfAt m (p.toNat+off)).toNat < 32768 ∨
      halfAt m (p.toNat+off) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    ReduceTrans (s,f,toEList [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,off⟩,.call 8,.drop]) (s,f,[]) := by
  have loaded := reduceTrans_append (local_half_load s f m p off 0 saved binding memory capacity)
    [.basic (.call 8),.basic .drop]
  have decoded := reduceTrans_append (decode_call_correct s f env.inst (halfAt m (p.toNat+off))
    env.decodeAddress env.requireAddress valid (by rw [instEq]; exact env.decodeBinding)
    (by rw [funcs]; exact env.decodeClosure) env.requireBinding (by rw [funcs]; exact env.requireClosure)) [.basic .drop]
  have finish : ReduceTuple (s,f,[const32 (halfAt m (p.toNat+off)),.basic .drop]) (s,f,[]) :=
    .simple (.drop (v := .int32 (halfAt m (p.toNat+off))))
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using
    (loaded.trans decoded).tail finish

/-- Full original atom branch validates both fields, then leaves its real early return pending. -/
theorem addr_atom_branch (env : AddrRuntime) (s : StoreRecord) (f : Frame) (m : Memory) (p : I32)
    (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs) (saved : f.locs[0]? = some (.int32 p))
    (room : p.toNat+3 < 32768) (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (capacity : p.toNat+4 ≤ lengthMem m)
    (validHead : (halfAt m p.toNat).toNat < 32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (validTail : (halfAt m (p.toNat+2)).toNat < 32768 ∨ halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    ReduceTrans (s,f,toEList FieldBody.addrAtom) (s,f,[const32 p,.basic .return_]) := by
  let firstField : Wasm.Expr := [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,0⟩,.call 8,.drop]
  let secondField : Wasm.Expr := [.getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,2⟩,.call 8,.drop]
  let ending : Wasm.Expr := [.getLocal 0,.return_]
  have head := addr_atomic_field env s f m p 0 instEq funcs saved binding memory (by omega) (by simpa using validHead)
  have tail := addr_atomic_field env s f m p 2 instEq funcs saved binding memory capacity validTail
  have last : ReduceTrans (s,f,toEList ending) (s,f,[const32 p,.basic .return_]) :=
    .tail .refl (reduce_append (Reduce.getLocal saved) [.basic .return_])
  have guard := reduceTrans_append (addr_atom_guard env s f p instEq funcs saved room) (toEList addrAtomFields)
  have headRest := reduceTrans_append head (toEList (secondField ++ ending))
  have tailRest := reduceTrans_append tail (toEList ending)
  simpa only [ReduceTrans,ReduceTuple,addr_atom_exact,addrAtomFields,toEList,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.append_assoc,firstField,secondField,ending,List.cons_append] using
    ((guard.trans headRest).trans tailRest).trans last

/-- Complete actual native addr9 atom call, two16bit validations and real early return to caller. -/
theorem addr_atom_call_correct (env : AddrRuntime) (s : StoreRecord) (caller : Frame) (m : Memory) (p : I32)
    (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs) (room : p.toNat+3 < 32768)
    (binding : env.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m) (capacity : p.toNat+4 ≤ lengthMem m)
    (validHead : (halfAt m p.toNat).toNat < 32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (validTail : (halfAt m (p.toNat+2)).toNat < 32768 ∨ halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    ReduceTrans (s,caller,[const32 p,.basic (.call 9)]) (s,caller,[const32 p]) := by
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (BitVec.ofNat 32 0)]}
  let rest := toEList FieldBody.addrCell
  have saved : entry.locs[0]? = some (.int32 p) := by simp [entry]
  have call : ReduceTuple (s,caller,[const32 p,.basic (.call 9)]) (s,caller,[const32 p,.invoke env.addrAddress]) :=
    reduce_context (Reduce.call (by rw [instEq]; exact env.addrBinding)) [const32 p] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 p,.invoke env.addrAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList FieldBody.addr)]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf [.i32] [.i32]) [.i32] FieldBody.addr)
      [.i32] [.i32] [.int32 p] 1 1 [.int32 (BitVec.ofNat 32 0)] env.inst
      (by rw [funcs]; exact env.addrClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have select := reduceTrans_append (addr_atom_check s entry p saved (by omega)) rest
  have enter : ReduceTuple (s,entry,[.basic (.block (.result none) FieldBody.addrAtom)] ++ rest)
      (s,entry,[.label 0 [] (toEList FieldBody.addrAtom)] ++ rest) :=
    reduce_append (Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl) rest
  have initial : ReduceTrans (s,caller,[const32 p,.basic (.call 9)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList FieldBody.addr)]]) := .tail (.tail .refl call) invoke
  have branch := addr_atom_branch env s entry m p rfl funcs saved room binding memory capacity validHead validTail
  have branchWrapped := reduceTrans_native_context
    (reduceTrans_append (reduceTrans_label_context branch 0) rest) caller 1
  have select' : ReduceTrans (s,entry,toEList FieldBody.addr)
      (s,entry,[.basic (.block (.result none) FieldBody.addrAtom)] ++ rest) := by
    simpa only [ReduceTrans,ReduceTuple,FieldBody.addr,toEList,List.map_append,rest] using select
  have prepared := initial.trans (reduceTrans_native_context (select'.tail enter) caller 1)
  exact (prepared.trans branchWrapped).tail (copy_atom_return s caller entry p rest)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.addr_atom_exact
#print axioms SectorLisp.WasmBridge.addr_atom_check
#print axioms SectorLisp.WasmBridge.addr_atom_guard
#print axioms SectorLisp.WasmBridge.addr_atomic_field
#print axioms SectorLisp.WasmBridge.addr_atom_branch
#print axioms SectorLisp.WasmBridge.addr_atom_call_correct
