import SectorLispWasm.InternCopyCorrect

namespace SectorLisp.WasmBridge
open Wasm

def internAtomLimitCheck : Wasm.Expr := [.getLocal 3,.getGlobal 6,.relop .i32 (.i (.le .u))]
def internFixedAtomCheck : Wasm.Expr := [.getLocal 3,.const (.int32 32768),.relop .i32 (.i (.le .u))]

/-- Actual end-local/atom-limit-global comparison, using natural nonwrapping bounds. -/
theorem intern_atom_limit_check (s : StoreRecord) (f : Frame) (finish limit : Nat) (g : Global)
    (saved : f.locs[3]? = some (.int32 (BitVec.ofNat 32 finish)))
    (binding : f.inst.globs[6]? = some 6) (found : s.globals[6]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 limit))
    (finishFits : finish < 4294967296) (limitFits : limit < 4294967296) (room : finish≤limit) :
    ReduceTrans (s,f,toEList internAtomLimitCheck) (s,f,[const32 1]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.le .u)))
  have read : ReduceTuple (s,f,toEList internAtomLimitCheck)
      (s,f,[const32 (BitVec.ofNat 32 finish),.basic (.getGlobal 6),cmp]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.getGlobal 6),cmp]
  have globalRead : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 finish),.basic (.getGlobal 6),cmp])
      (s,f,[const32 (BitVec.ofNat 32 finish),const32 (BitVec.ofNat 32 limit),cmp]) := by
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_context (global_read_step s f 6 6 g binding found) [const32 (BitVec.ofNat 32 finish)] [cmp] rfl
  have yes : appRelop (.i (.le .u)) (.int32 (BitVec.ofNat 32 finish)) (.int32 (BitVec.ofNat 32 limit))=true := by
    change Bool.not (decide ((BitVec.ofNat 32 limit).toNat < (BitVec.ofNat 32 finish).toNat))=true
    rw [show (BitVec.ofNat 32 finish).toNat=finish from Nat.mod_eq_of_lt finishFits,
      show (BitVec.ofNat 32 limit).toNat=limit from Nat.mod_eq_of_lt limitFits]
    simp [show ¬limit<finish by omega]
  have comparison : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 finish),const32 (BitVec.ofNat 32 limit),cmp])
      (s,f,[const32 1]) := by
    simpa only [ReduceTuple,cmp,const32,yes,wasmBool,ite_true,Int.one,BitVec.ofNat_eq_ofNat] using
      (Reduce.simple (ReduceSimple.relop (v1 := .int32 (BitVec.ofNat 32 finish))
        (v2 := .int32 (BitVec.ofNat 32 limit)) (t := .i32) (op := .i (.le .u)) rfl rfl rfl))
  exact .tail (.tail (.tail .refl read) globalRead) comparison

/-- The complete actual two-limit capacity guard and native require5 successful return. -/
theorem intern_capacity_correct (s : StoreRecord) (f : Frame) (finish limit : Nat) (g : Global) (address : Nat)
    (saved : f.locs[3]? = some (.int32 (BitVec.ofNat 32 finish)))
    (binding : f.inst.globs[6]? = some 6) (found : s.globals[6]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 limit))
    (limitFits : limit < 4294967296) (room : finish≤limit) (atom : finish≤32768)
    (requireBinding : f.inst.funcs[5]? = some address)
    (requireClosure : s.funcs[address]? = some (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList InternBody.capacity) (s,f,[]) := by
  let rest : List AdministrativeInstruction := [.basic (.binop .i32 (.i .and)),const32 3,const32 0,.basic (.call 5)]
  have limitCheck := intern_atom_limit_check s f finish limit g saved binding found value (by omega) limitFits room
  have fixedCheck := local_constant_comparison s f 3 (BitVec.ofNat 32 finish) 32768 (.le .u) saved
  have yes : appRelop (.i (.le .u)) (.int32 (BitVec.ofNat 32 finish)) (.int32 32768)=true := by
    change Bool.not (decide (32768 < (BitVec.ofNat 32 finish).toNat))=true
    rw [show (BitVec.ofNat 32 finish).toNat=finish from Nat.mod_eq_of_lt (by omega)]
    simp [show ¬32768<finish by omega]
  rw [yes] at fixedCheck
  have fixed : ReduceTrans (s,f,toEList internFixedAtomCheck) (s,f,[const32 1]) := by
    simpa only [ReduceTrans,ReduceTuple,internFixedAtomCheck,toEList,List.map_cons,List.map_nil,wasmBool,ite_true,
      Int.one,BitVec.ofNat_eq_ofNat] using fixedCheck
  have both : ReduceTrans (s,f,toEList InternBody.capacity) (s,f,[const32 1,const32 1] ++ rest) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.capacity,internAtomLimitCheck,internFixedAtomCheck,toEList,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,rest,const32] using
      (reduceTrans_append limitCheck (toEList internFixedAtomCheck ++ rest)).trans
        (reduceTrans_context fixed [const32 1] rest rfl)
  have join : ReduceTuple (s,f,[const32 1,const32 1] ++ rest)
      (s,f,[const32 1,const32 3,const32 0,.basic (.call 5)]) := by
    exact reduce_append (Reduce.simple (ReduceSimple.binopSuccess rfl rfl rfl rfl))
      [const32 3,const32 0,.basic (.call 5)]
  exact (both.tail join).trans (require_call_execution s f f.inst address 1 3 0 requireBinding requireClosure (by decide))

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_atom_limit_check
#print axioms SectorLisp.WasmBridge.intern_capacity_correct
