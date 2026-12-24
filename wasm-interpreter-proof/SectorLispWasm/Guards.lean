import SectorLispWasm.Calls
import SectorLispWasm.GuardBody

namespace SectorLisp.WasmBridge
open Wasm

/-- The concrete require body returns normally when its first argument is nonzero.
No execution of the abort host import is assumed or needed on this path. -/
theorem require_body_execution (s : StoreRecord) (f : Frame) (ok : I32)
    (lookup : f.locs[0]? = some (.int32 ok)) (nonzero : ok ≠ 0) :
    ReduceTrans (s,f,toEList GuardBody.requireBody) (s,f,[]) := by
  let branch : BasicInstruction := .if_ (.result none)
    [.getLocal 1,.getLocal 2,.call 4,.unreachable] []
  have h1 : ReduceTuple (s,f,toEList GuardBody.requireBody)
      (s,f,[const32 ok,.basic (.testop .i32 .eqz),.basic branch]) := by
    simpa only [ReduceTuple, toEList, GuardBody.requireBody, branch, const32,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
      reduce_append (Reduce.getLocal lookup) [.basic (.testop .i32 .eqz),.basic branch]
  have eqz : wasmBool (Int.ieqz ok) = 0 := by
    have hn : (0 : I32) ≠ ok := Ne.symm nonzero
    simp [Int.ieqz, Int.ieq, Int.zero, wasmBool]
    exact hn
  have h2 : ReduceTuple (s,f,[const32 ok,.basic (.testop .i32 .eqz),.basic branch])
      (s,f,[const32 0,.basic branch]) := by
    simpa only [ReduceTuple, const32, eqz, List.cons_append, List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c := ok))) [.basic branch]
  have h3 : ReduceTuple (s,f,[const32 0,.basic branch])
      (s,f,[.basic (.block (.result none) [])]) :=
    Reduce.simple (ReduceSimple.ifFalse rfl)
  have h4 : ReduceTuple (s,f,[.basic (.block (.result none) [])])
      (s,f,[.label 0 [] []]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have h5 : ReduceTuple (s,f,[.label 0 [] []]) (s,f,[]) :=
    .simple (.labelConst rfl)
  exact .tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5

/-- Complete direct/native invocation and normal return of require, with explicit closure binding. -/
theorem require_call_execution (s : StoreRecord) (caller : Frame) (inst : Instance)
    (address : Nat) (ok code detail : I32)
    (lookup : caller.inst.funcs[5]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (nonzero : ok ≠ 0) :
    ReduceTrans (s,caller,[const32 ok,const32 code,const32 detail,.basic (.call 5)])
      (s,caller,[]) := by
  let frame : Frame := {locs := [.int32 ok,.int32 code,.int32 detail], inst := inst}
  have exec : ReduceTrans (s,frame,toEList GuardBody.requireBody) (s,frame,[]) :=
    require_body_execution s frame ok (by simp [frame]) nonzero
  simpa only [frame, nZeros, List.map_nil, List.append_nil, vToEList,
    List.map_cons, const32, List.cons_append, List.nil_append] using
    call_native_execution s s caller frame inst 5 address [.i32,.i32,.i32] [] []
      GuardBody.requireBody [.int32 ok,.int32 code,.int32 detail] [] lookup closure rfl rfl exec

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.require_body_execution
#print axioms SectorLisp.WasmBridge.require_call_execution
