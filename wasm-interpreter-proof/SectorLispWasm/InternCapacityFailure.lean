import SectorLispWasm.InternNewGuard
import SectorLispWasm.AbortCore

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- The actual atom-limit comparison returns either Boolean value; both operands
are bounded natural words, so the comparison does not wrap. -/
theorem intern_atom_limit_value (s : StoreRecord) (f : Frame) (finish limit : Nat) (g : Global)
    (saved : f.locs[3]? = some (.int32 (BitVec.ofNat 32 finish)))
    (binding : f.inst.globs[6]? = some 6) (found : s.globals[6]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 limit))
    (finishFits : finish < 4294967296) (limitFits : limit < 4294967296) :
    ReduceTrans (s,f,toEList internAtomLimitCheck) (s,f,[const32 (if finish≤limit then 1 else 0)]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.le .u)))
  have read : ReduceTuple (s,f,toEList internAtomLimitCheck)
      (s,f,[const32 (BitVec.ofNat 32 finish),.basic (.getGlobal 6),cmp]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.getGlobal 6),cmp]
  have globalRead : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 finish),.basic (.getGlobal 6),cmp])
      (s,f,[const32 (BitVec.ofNat 32 finish),const32 (BitVec.ofNat 32 limit),cmp]) := by
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_context (global_read_step s f 6 6 g binding found) [const32 (BitVec.ofNat 32 finish)] [cmp] rfl
  have comparisonValue : appRelop (.i (.le .u)) (.int32 (BitVec.ofNat 32 finish)) (.int32 (BitVec.ofNat 32 limit))=decide (finish≤limit) := by
    change Bool.not (decide ((BitVec.ofNat 32 limit).toNat < (BitVec.ofNat 32 finish).toNat))=decide (finish≤limit)
    rw [show (BitVec.ofNat 32 finish).toNat=finish from Nat.mod_eq_of_lt finishFits,
      show (BitVec.ofNat 32 limit).toNat=limit from Nat.mod_eq_of_lt limitFits]
    by_cases h : finish≤limit
    · simp [h,show ¬limit<finish by omega]
    · simp [h,show limit<finish by omega]
  have comparison : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 finish),const32 (BitVec.ofNat 32 limit),cmp])
      (s,f,[const32 (if finish≤limit then 1 else 0)]) := by
    simpa [ReduceTuple,cmp,const32,comparisonValue,wasmBool] using
      (Reduce.simple (ReduceSimple.relop (v1 := .int32 (BitVec.ofNat 32 finish))
        (v2 := .int32 (BitVec.ofNat 32 limit)) (t := .i32) (op := .i (.le .u)) rfl rfl rfl))
  exact .tail (.tail (.tail .refl read) globalRead) comparison

/-- Either actual capacity rejection constructs abort4 with reason3/detail0.
The complete conjunction and require5 call execute before the pending abort.
Neither successful creation nor any future failure run is a premise. -/
theorem intern_capacity_failure (s : StoreRecord) (f : Frame) (finish limit : Nat) (g : Global)
    (requireAddress abortAddress : Nat)
    (saved : f.locs[3]?=some (.int32 (BitVec.ofNat 32 finish)))
    (binding : f.inst.globs[6]?=some 6) (found : s.globals[6]?=some g)
    (value : g.val=.int32 (BitVec.ofNat 32 limit))
    (finishFits : finish<4294967296) (limitFits : limit<4294967296)
    (failed : limit<finish ∨ 32768<finish)
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f (toEList InternBody.capacity) 3 0 := by
  let first : I32 := if finish≤limit then 1 else 0
  let second : I32 := if finish≤32768 then 1 else 0
  let rest : List AdministrativeInstruction := [.basic (.binop .i32 (.i .and)),const32 3,const32 0,.basic (.call 5)]
  have limitCheck := intern_atom_limit_value s f finish limit g saved binding found value finishFits limitFits
  have fixedCheck := local_constant_comparison s f 3 (BitVec.ofNat 32 finish) 32768 (.le .u) saved
  have comparisonValue : appRelop (.i (.le .u)) (.int32 (BitVec.ofNat 32 finish)) (.int32 32768)=decide (finish≤32768) := by
    change Bool.not (decide (32768 < (BitVec.ofNat 32 finish).toNat))=decide (finish≤32768)
    rw [show (BitVec.ofNat 32 finish).toNat=finish from Nat.mod_eq_of_lt finishFits]
    by_cases h : finish≤32768
    · simp [h,show ¬32768<finish by omega]
    · simp [h,show 32768<finish by omega]
  rw [comparisonValue] at fixedCheck
  have fixed : ReduceTrans (s,f,toEList internFixedAtomCheck) (s,f,[const32 second]) := by
    simpa [ReduceTrans,ReduceTuple,internFixedAtomCheck,toEList,wasmBool,comparisonValue,second] using fixedCheck
  have both : ReduceTrans (s,f,toEList InternBody.capacity) (s,f,[const32 first,const32 second]++rest) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.capacity,internAtomLimitCheck,internFixedAtomCheck,toEList,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,rest,const32,first] using
      (reduceTrans_append limitCheck (toEList internFixedAtomCheck++rest)).trans
        (reduceTrans_context fixed [const32 first] rest rfl)
  have join : ReduceTuple (s,f,[const32 first,const32 second]++rest)
      (s,f,[const32 0,const32 3,const32 0,.basic (.call 5)]) := by
    by_cases h1 : finish≤limit <;> by_cases h2 : finish≤32768
    · omega
    all_goals
      simp only [first,second,h1,h2,ite_true,ite_false] 
      exact reduce_append (Reduce.simple (ReduceSimple.binopSuccess rfl rfl rfl rfl))
        [const32 3,const32 0,.basic (.call 5)]
  obtain ⟨out,hole,path,pending⟩ := require_zero_abort_path s f f.inst 3 0 requireAddress abortAddress
    requireBinding requireClosure abortBinding abortClosure
  exact ⟨out,hole,(both.tail join).trans path,pending⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_atom_limit_value
#print axioms SectorLisp.WasmBridge.intern_capacity_failure
