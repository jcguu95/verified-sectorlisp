import SectorLispWasm.FieldBody
import SectorLispWasm.Guards
import SectorLispWasm.Calls

namespace SectorLisp.WasmBridge
open Wasm

/-- Pointer acceptance is exactly the original atom-or-four-byte-aligned word check. -/
def pointerCondition (p : I32) : I32 :=
  wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 (BitVec.ofNat 32 32768))) ||| wasmBool (Int.ieqz (p &&& BitVec.ofNat 32 3))

/-- The source-level admissibility condition supplies a nonzero require argument. -/
theorem pointer_condition_nonzero (p : I32)
    (valid : p.toNat < 32768 ∨ p &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) :
    pointerCondition p ≠ BitVec.ofNat 32 0 := by
  have test : Int.ieqz (p &&& BitVec.ofNat 32 3) = decide (p &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0) := by
    by_cases zero : p &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0
    · rw [zero]; rfl
    · have flip : BitVec.ofNat 32 0 ≠ p &&& BitVec.ofNat 32 3 := Ne.symm zero
      simp [Int.ieqz,Int.ieq,Int.zero,zero,flip]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 (BitVec.ofNat 32 32768)) = decide (p.toNat < 32768) := rfl
  simp only [pointerCondition,comparison,test]
  rcases valid with atom | aligned
  · by_cases h : p &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0 <;>
      simp [atom,h,wasmBool]
  · by_cases h : p.toNat < 32768 <;>
      simp [aligned,h,wasmBool]

/-- Original local reads, unsigned comparison, bitmask, eqz and or; no condition-result premise. -/
theorem decode_arguments (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]? = some (.int32 p)) :
    ReduceTrans (s,f,toEList FieldBody.decode)
      (s,f,[const32 (pointerCondition p),const32 6,const32 p,.basic (.call 5),.basic (.getLocal 0)]) := by
  let atom := wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 (BitVec.ofNat 32 32768)))
  let masked := p &&& BitVec.ofNat 32 3
  let aligned := wasmBool (Int.ieqz masked)
  let tailCode : List AdministrativeInstruction := [const32 6,.basic (.getLocal 0),.basic (.call 5),.basic (.getLocal 0)]
  let middle : List AdministrativeInstruction := [.basic (.getLocal 0),const32 3,
    .basic (.binop .i32 (.i .and)),.basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode
  have read : ReduceTuple (s,f,toEList FieldBody.decode)
      (s,f,[const32 p,const32 32768,.basic (.relop .i32 (.i (.lt .u)))] ++ middle) :=
    reduce_append (Reduce.getLocal saved) ([const32 32768,.basic (.relop .i32 (.i (.lt .u)))] ++ middle)
  have compare : ReduceTuple (s,f,[const32 p,const32 32768,.basic (.relop .i32 (.i (.lt .u)))] ++ middle)
      (s,f,[const32 atom] ++ middle) :=
    reduce_append (.simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
      (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)) middle
  have second : ReduceTuple (s,f,[const32 atom] ++ middle)
      (s,f,[const32 atom,const32 p,const32 3,.basic (.binop .i32 (.i .and)),
        .basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode) :=
    reduce_context (Reduce.getLocal saved) [const32 atom]
      ([const32 3,.basic (.binop .i32 (.i .and)),.basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode) rfl
  have mask : ReduceTuple
      (s,f,[const32 atom,const32 p,const32 3,.basic (.binop .i32 (.i .and)),
        .basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode)
      (s,f,[const32 atom,const32 masked,.basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode) := by
    have base : Reduce s f [const32 p,const32 3,.basic (.binop .i32 (.i .and))]
        s f [const32 masked] := .simple (.binopSuccess rfl rfl rfl rfl)
    exact reduce_context base [const32 atom]
        ([.basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode : List AdministrativeInstruction) rfl
  have tested : ReduceTuple
      (s,f,[const32 atom,const32 masked,.basic (.testop .i32 .eqz),.basic (.binop .i32 (.i .or))] ++ tailCode)
      (s,f,[const32 atom,const32 aligned,.basic (.binop .i32 (.i .or))] ++ tailCode) := by
    have base : Reduce s f [const32 masked,.basic (.testop .i32 .eqz)] s f [const32 aligned] :=
      .simple (.testopI32 (c := masked))
    exact reduce_context base [const32 atom] ([.basic (.binop .i32 (.i .or))] ++ tailCode : List AdministrativeInstruction) rfl
  have joined : ReduceTuple (s,f,[const32 atom,const32 aligned,.basic (.binop .i32 (.i .or))] ++ tailCode)
      (s,f,[const32 (pointerCondition p)] ++ tailCode) :=
    reduce_append (.simple (.binopSuccess (v1 := .int32 atom) (v2 := .int32 aligned) rfl rfl rfl rfl)) tailCode
  have detail : ReduceTuple (s,f,[const32 (pointerCondition p)] ++ tailCode)
      (s,f,[const32 (pointerCondition p),const32 6,const32 p,.basic (.call 5),.basic (.getLocal 0)]) :=
    reduce_context (Reduce.getLocal saved) [const32 (pointerCondition p),const32 6]
      [.basic (.call 5),.basic (.getLocal 0)] rfl
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail .refl read) compare) second) mask) tested) joined) detail

/-- Entire original pointer decoder body, successful native require and final saved-word read. -/
theorem decode_body_correct (s : StoreRecord) (f : Frame) (p : I32) (requireAddress : Nat)
    (saved : f.locs[0]? = some (.int32 p))
    (valid : p.toNat < 32768 ∨ p &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (binding : f.inst.funcs[5]? = some requireAddress)
    (closure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList FieldBody.decode) (s,f,[const32 p]) := by
  have args := decode_arguments s f p saved
  have guard := reduceTrans_append
    (require_call_execution s f f.inst requireAddress (pointerCondition p) 6 p binding closure
      (pointer_condition_nonzero p valid)) [.basic (.getLocal 0)]
  have guard' : ReduceTrans
      (s,f,[const32 (pointerCondition p),const32 6,const32 p,.basic (.call 5),.basic (.getLocal 0)])
      (s,f,[.basic (.getLocal 0)]) := by simpa only [List.cons_append,List.nil_append] using guard
  exact (args.trans guard').tail (Reduce.getLocal saved)

/-- Actual native decoder8 invocation, concrete full body and caller return. -/
theorem decode_call_correct (s : StoreRecord) (caller : Frame) (inst : Instance) (p : I32)
    (decodeAddress requireAddress : Nat)
    (valid : p.toNat < 32768 ∨ p &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0)
    (decodeBinding : caller.inst.funcs[8]? = some decodeAddress)
    (decodeClosure : s.funcs[decodeAddress]? = some
      (.funcNative inst (.tf [.i32] [.i32]) [] FieldBody.decode))
    (requireBinding : inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,caller,[const32 p,.basic (.call 8)]) (s,caller,[const32 p]) := by
  let entry : Frame := {inst := inst,locs := [.int32 p]}
  have body := decode_body_correct s entry p requireAddress (by simp [entry]) valid
    requireBinding requireClosure
  have invoked := call_native_execution s s caller entry inst 8 decodeAddress [.i32] [.i32] []
    FieldBody.decode [.int32 p] [.int32 p] decodeBinding decodeClosure rfl rfl body
  simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using invoked

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.pointer_condition_nonzero
#print axioms SectorLisp.WasmBridge.decode_arguments
#print axioms SectorLisp.WasmBridge.decode_body_correct

#print axioms SectorLisp.WasmBridge.decode_call_correct
