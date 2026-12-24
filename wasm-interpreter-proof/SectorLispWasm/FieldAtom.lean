import SectorLispWasm.FieldCell
import SectorLispWasm.AddrAtom

namespace SectorLisp.WasmBridge
open Wasm
theorem field_atom_select (s : StoreRecord) (f : Frame) (p : I32) (shortOffset wordOffset : Nat)
    (saved : f.locs[0]? = some (.int32 p)) (atom : p.toNat < 32768) :
    ReduceTrans (s,f,toEList ((fieldCode shortOffset wordOffset).drop 3))
      (s,f,[.basic (.block (.result (some .i32)) [.getLocal 1,.load .i32 (some (.i16,.u)) ⟨0,1,shortOffset⟩])]) := by
  let yes : Wasm.Expr := [.getLocal 1,.load .i32 (some (.i16,.u)) ⟨0,1,shortOffset⟩]
  let no : Wasm.Expr := [.getLocal 1,.load .i32 none ⟨0,2,wordOffset⟩]
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result (some .i32)) yes no)
  have read : ReduceTuple (s,f,toEList ((fieldCode shortOffset wordOffset).drop 3))
      (s,f,[const32 p,const32 32768,cmp,branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = true := by
    change decide (p.toNat < 32768) = true
    simp only [atom,decide_true]
  have compare : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 1,branch]) := by
    have step : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step [branch]
  exact .tail (.tail (.tail .refl read) compare) (.simple (.ifTrue (by decide)))


/-- Entire original atom field body: actual address validation, saved offset and typed16bit load. -/
theorem field_atom_body_correct (env : AddrRuntime) (s : StoreRecord) (f : Frame) (m : Memory)
    (p : I32) (shortOffset wordOffset : Nat) (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 p)) (locals : 1 < f.locs.length) (room : p.toNat+3 < 32768)
    (binding : env.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (capacity : p.toNat+4 ≤ lengthMem m) (fieldCapacity : p.toNat+shortOffset+2 ≤ lengthMem m)
    (validHead : (halfAt m p.toNat).toNat < 32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (validTail : (halfAt m (p.toNat+2)).toNat < 32768 ∨ halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    ReduceTrans (s,f,toEList (fieldCode shortOffset wordOffset))
      (s,setLocalFrame f 1 (.int32 p),[const32 (halfAt m (p.toNat+shortOffset))]) := by
  let ready := setLocalFrame f 1 (.int32 p)
  let rest := toEList ((fieldCode shortOffset wordOffset).drop 3)
  have read : ReduceTuple (s,f,toEList (fieldCode shortOffset wordOffset))
      (s,f,[const32 p,.basic (.call 9),.basic (.setLocal 1)] ++ rest) := by
    have base : Reduce s f [.basic (.getLocal 0)] s f [const32 p] := Reduce.getLocal saved
    exact reduce_append base ([.basic (.call 9),.basic (.setLocal 1)] ++ rest)
  have addressed := addr_atom_call_correct env s f m p instEq funcs room binding memory capacity validHead validTail
  have addressRest := reduceTrans_append addressed ([.basic (.setLocal 1)] ++ rest)
  have assigned : ReduceTuple (s,f,[const32 p,.basic (.setLocal 1)] ++ rest) (s,ready,rest) := by
    have assign : Reduce s f [const32 p,.basic (.setLocal 1)] s ready [] := Reduce.setLocal rfl locals rfl
    simpa only [ReduceTuple,List.nil_append] using reduce_append assign rest
  have start := ((show ReduceTrans (s,f,toEList (fieldCode shortOffset wordOffset))
    (s,f,[const32 p,.basic (.call 9),.basic (.setLocal 1)] ++ rest) from .tail .refl read).trans addressRest).tail assigned
  have savedP : ready.locs[0]? = some (.int32 p) := by
    simpa only [ready,setLocalFrame_other f 1 0 (.int32 p) (by decide)] using saved
  have savedA : ready.locs[1]? = some (.int32 p) := by
    simpa only [ready,setLocalFrame] using List.getElem?_set_self locals
  have choose := field_atom_select s ready p shortOffset wordOffset savedP (by omega)
  have loaded := local_half_load s ready m p shortOffset 1 savedA
    (by rw [show ready.inst=env.inst from instEq]; exact binding) memory fieldCapacity
  exact (start.trans choose).trans (value_block_execution loaded)

/-- Complete actual native car10 atom call, with both original field validations and caller return. -/
theorem car_atom_correct (env : FieldRuntime) (s : StoreRecord) (caller : Frame) (m : Memory) (p : I32)
    (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs) (room : p.toNat+3 < 32768)
    (memory : s.mems[0]? = some m) (capacity : p.toNat+4 ≤ lengthMem m)
    (validHead : (halfAt m p.toNat).toNat < 32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (validTail : (halfAt m (p.toNat+2)).toNat < 32768 ∨ halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    ReduceTrans (s,caller,[const32 p,.basic (.call 10)])
      (s,caller,[const32 (halfAt m (p.toNat+0))]) := by
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (BitVec.ofNat 32 0)]}
  have body := field_atom_body_correct env.toAddrRuntime s entry m p 0 0 rfl funcs
    (by simp [entry]) (by simp [entry]) room env.memoryBinding memory capacity (by omega) validHead validTail
  rw [← car_field_exact] at body
  have called := call_native_execution s s caller (setLocalFrame entry 1 (.int32 p))
    env.inst 10 env.carAddress [.i32] [.i32] [.i32] FieldBody.car
    [.int32 p] [.int32 (halfAt m (p.toNat+0))]
    (by rw [instEq]; exact env.carBinding) (by rw [funcs]; exact env.carClosure) rfl rfl body
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called

/-- Complete actual native cdr11 atom call, with both original field validations and caller return. -/
theorem cdr_atom_correct (env : FieldRuntime) (s : StoreRecord) (caller : Frame) (m : Memory) (p : I32)
    (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs) (room : p.toNat+3 < 32768)
    (memory : s.mems[0]? = some m) (capacity : p.toNat+4 ≤ lengthMem m)
    (validHead : (halfAt m p.toNat).toNat < 32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (validTail : (halfAt m (p.toNat+2)).toNat < 32768 ∨ halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    ReduceTrans (s,caller,[const32 p,.basic (.call 11)])
      (s,caller,[const32 (halfAt m (p.toNat+2))]) := by
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 (BitVec.ofNat 32 0)]}
  have body := field_atom_body_correct env.toAddrRuntime s entry m p 2 4 rfl funcs
    (by simp [entry]) (by simp [entry]) room env.memoryBinding memory capacity (by omega) validHead validTail
  rw [← cdr_field_exact] at body
  have called := call_native_execution s s caller (setLocalFrame entry 1 (.int32 p))
    env.inst 11 env.cdrAddress [.i32] [.i32] [.i32] FieldBody.cdr
    [.int32 p] [.int32 (halfAt m (p.toNat+2))]
    (by rw [instEq]; exact env.cdrBinding) (by rw [funcs]; exact env.cdrClosure) rfl rfl body
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.field_atom_select
#print axioms SectorLisp.WasmBridge.field_atom_body_correct
#print axioms SectorLisp.WasmBridge.car_atom_correct
#print axioms SectorLisp.WasmBridge.cdr_atom_correct
