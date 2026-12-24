import SectorLispWasm.AddrCell
import SectorLispWasm.PutControl

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def fieldCode (shortOffset wordOffset : Nat) : Wasm.Expr := [.getLocal 0,.call 9,.setLocal 1,
  .getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),.if_ (.result (some .i32))
    [.getLocal 1,.load .i32 (some (.i16,.u)) ⟨0,1,shortOffset⟩]
    [.getLocal 1,.load .i32 none ⟨0,2,wordOffset⟩]]

theorem car_field_exact : FieldBody.car = fieldCode 0 0 := rfl
theorem cdr_field_exact : FieldBody.cdr = fieldCode 2 4 := rfl

/-- Actual unsigned tag and typed if choose the cell's original word-load block. -/
theorem field_cell_select (s : StoreRecord) (f : Frame) (p : I32) (shortOffset wordOffset : Nat)
    (saved : f.locs[0]? = some (.int32 p)) (cell : 32768 ≤ p.toNat) :
    ReduceTrans (s,f,toEList ((fieldCode shortOffset wordOffset).drop 3))
      (s,f,[.basic (.block (.result (some .i32)) [.getLocal 1,.load .i32 none ⟨0,2,wordOffset⟩])]) := by
  let yes : Wasm.Expr := [.getLocal 1,.load .i32 (some (.i16,.u)) ⟨0,1,shortOffset⟩]
  let no : Wasm.Expr := [.getLocal 1,.load .i32 none ⟨0,2,wordOffset⟩]
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result (some .i32)) yes no)
  have read : ReduceTuple (s,f,toEList ((fieldCode shortOffset wordOffset).drop 3))
      (s,f,[const32 p,const32 32768,cmp,branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = false := by
    change decide (p.toNat < 32768) = false
    simp only [show ¬p.toNat<32768 by omega,decide_false]
  have compare : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 0,branch]) := by
    have step : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step [branch]
  exact .tail (.tail (.tail .refl read) compare) (.simple (.ifFalse rfl))

/-- Full actual field body on a source cell: native addr9, saved physical address, typed load. -/
theorem field_cell_body_correct (env : AddrRuntime) (s : StoreRecord) (f : Frame) (m : Memory)
    (index count shortOffset wordOffset : Nat) (g : Global)
    (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 (runtimeWord (.cell index)))) (locals : 1 < f.locs.length)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (room : index < count)
    (memoryBinding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (fits : cellAddress index < 4294967296) (capacity : cellAddress index+wordOffset+4 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList (fieldCode shortOffset wordOffset))
      (s,setLocalFrame f 1 (.int32 (BitVec.ofNat 32 (cellAddress index))),
        [const32 (load32 (memoryView m.data) (cellAddress index+wordOffset))]) := by
  let p := runtimeWord (.cell index)
  let a := BitVec.ofNat 32 (cellAddress index)
  let ready := setLocalFrame f 1 (.int32 a)
  let rest := toEList ((fieldCode shortOffset wordOffset).drop 3)
  have read : ReduceTuple (s,f,toEList (fieldCode shortOffset wordOffset))
      (s,f,[const32 p,.basic (.call 9),.basic (.setLocal 1)] ++ rest) := by
    have base : Reduce s f [.basic (.getLocal 0)] s f [const32 p] := Reduce.getLocal saved
    exact reduce_append base ([.basic (.call 9),.basic (.setLocal 1)] ++ rest)

  have addressed := addr_cell_call_correct env s f index count g instEq funcs lookup value bound countFits room
  have addressRest := reduceTrans_append addressed ([.basic (.setLocal 1)] ++ rest)
  have assigned : ReduceTuple (s,f,[const32 a,.basic (.setLocal 1)] ++ rest) (s,ready,rest) := by
    have assign : Reduce s f [const32 a,.basic (.setLocal 1)] s ready [] :=
      Reduce.setLocal (v := .int32 a) rfl locals rfl
    simpa only [ReduceTuple,List.nil_append] using reduce_append assign rest
  have start := ((show ReduceTrans (s,f,toEList (fieldCode shortOffset wordOffset))
    (s,f,[const32 p,.basic (.call 9),.basic (.setLocal 1)] ++ rest) from .tail .refl read).trans addressRest).tail assigned
  have savedP : ready.locs[0]? = some (.int32 p) := by
    simpa only [ready,setLocalFrame_other f 1 0 (.int32 a) (by decide)] using saved
  have savedA : ready.locs[1]? = some (.int32 a) := by
    simpa only [ready,setLocalFrame] using List.getElem?_set_self locals
  have choose := field_cell_select s ready p shortOffset wordOffset savedP (copy_cell_tag index bound)
  have actual : a.toNat = cellAddress index := Nat.mod_eq_of_lt fits
  have loaded : Reduce s ready [const32 a,.basic (.load .i32 none ⟨0,2,wordOffset⟩)] s ready
      [const32 (load32 (memoryView m.data) (cellAddress index+wordOffset))] := by
    simpa only [actual] using load_word_step_offset s ready m a wordOffset memoryBinding memory (by rw [actual]; exact capacity)
  have loadRead : ReduceTuple (s,ready,toEList [.getLocal 1,.load .i32 none ⟨0,2,wordOffset⟩])
      (s,ready,[const32 a,.basic (.load .i32 none ⟨0,2,wordOffset⟩)]) :=
    reduce_append (Reduce.getLocal savedA) [.basic (.load .i32 none ⟨0,2,wordOffset⟩)]
  have loadRun : ReduceTrans (s,ready,toEList [.getLocal 1,.load .i32 none ⟨0,2,wordOffset⟩])
      (s,ready,[const32 (load32 (memoryView m.data) (cellAddress index+wordOffset))]) := .tail (.tail .refl loadRead) loaded
  exact (start.trans choose).trans (value_block_execution loadRun)

/-- Original field function closures and memory0, extending the concrete address dependencies. -/
structure FieldRuntime extends AddrRuntime where
  carAddress : Nat
  cdrAddress : Nat
  carBinding : inst.funcs[10]? = some carAddress
  cdrBinding : inst.funcs[11]? = some cdrAddress
  carClosure : funcs[carAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.car)
  cdrClosure : funcs[cdrAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.cdr)
  memoryBinding : inst.memory[0]? = some 0

/-- Complete actual native car10 cell call, including its original address call and caller return. -/
theorem car_cell_correct (env : FieldRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (index count : Nat) (g : Global) (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (room : index < count)
    (memory : s.mems[0]? = some m) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+0+4 ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.cell index)),.basic (.call 10)])
      (s,caller,[const32 (load32 (memoryView m.data) (cellAddress index+0))]) := by
  let entry : Frame := {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 (BitVec.ofNat 32 0)]}
  have body := field_cell_body_correct env.toAddrRuntime s entry m index count 0 0 g rfl funcs
    (by simp [entry]) (by simp [entry]) lookup value bound countFits room env.memoryBinding memory fits capacity
  rw [← car_field_exact] at body
  have called := call_native_execution s s caller (setLocalFrame entry 1 (.int32 (BitVec.ofNat 32 (cellAddress index))))
    env.inst 10 env.carAddress [.i32] [.i32] [.i32] FieldBody.car
    [.int32 (runtimeWord (.cell index))] [.int32 (load32 (memoryView m.data) (cellAddress index+0))]
    (by rw [instEq]; exact env.carBinding) (by rw [funcs]; exact env.carClosure) rfl rfl body
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called

/-- Complete actual native cdr11 cell call, including its original address call and caller return. -/
theorem cdr_cell_correct (env : FieldRuntime) (s : StoreRecord) (caller : Frame) (m : Memory)
    (index count : Nat) (g : Global) (instEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (room : index < count)
    (memory : s.mems[0]? = some m) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+4+4 ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.cell index)),.basic (.call 11)])
      (s,caller,[const32 (load32 (memoryView m.data) (cellAddress index+4))]) := by
  let entry : Frame := {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 (BitVec.ofNat 32 0)]}
  have body := field_cell_body_correct env.toAddrRuntime s entry m index count 2 4 g rfl funcs
    (by simp [entry]) (by simp [entry]) lookup value bound countFits room env.memoryBinding memory fits capacity
  rw [← cdr_field_exact] at body
  have called := call_native_execution s s caller (setLocalFrame entry 1 (.int32 (BitVec.ofNat 32 (cellAddress index))))
    env.inst 11 env.cdrAddress [.i32] [.i32] [.i32] FieldBody.cdr
    [.int32 (runtimeWord (.cell index))] [.int32 (load32 (memoryView m.data) (cellAddress index+4))]
    (by rw [instEq]; exact env.cdrBinding) (by rw [funcs]; exact env.cdrClosure) rfl rfl body
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.car_field_exact
#print axioms SectorLisp.WasmBridge.cdr_field_exact
#print axioms SectorLisp.WasmBridge.field_cell_select
#print axioms SectorLisp.WasmBridge.field_cell_body_correct
#print axioms SectorLisp.WasmBridge.car_cell_correct
#print axioms SectorLisp.WasmBridge.cdr_cell_correct
