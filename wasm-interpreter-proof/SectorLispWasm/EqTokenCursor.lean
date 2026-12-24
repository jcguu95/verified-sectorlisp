import SectorLispWasm.EqTokenBytes

namespace SectorLisp.WasmBridge
open Wasm

/-- The original loop test falls through while the cursor is below count. -/
theorem eq_token_test_continue (s : StoreRecord) (f : Frame) (i count : Nat)
    (savedCursor : f.locs[2]? = some (.int32 (BitVec.ofNat 32 i)))
    (savedCount : f.locs[1]? = some (.int32 (BitVec.ofNat 32 count)))
    (iFits : i < 4294967296) (countFits : count < 4294967296) (before : i < count) :
    ReduceTrans (s,f,toEList EqTokenBody.test) (s,f,[]) := by
  have cmp := reduceTrans_append (local_ge_execution s f 2 1 (BitVec.ofNat 32 i)
    (BitVec.ofNat 32 count) savedCursor savedCount) [.basic (.brIf 1)]
  have zero : wasmBool (!(decide ((BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 count).toNat))) = (0 : I32) := by
    rw [show (BitVec.ofNat 32 i).toNat = i from Nat.mod_eq_of_lt iFits,
      show (BitVec.ofNat 32 count).toNat = count from Nat.mod_eq_of_lt countFits]
    simp only [before,decide_true]
    rfl
  have cmp' : ReduceTrans (s,f,toEList EqTokenBody.test) (s,f,[const32 0,.basic (.brIf 1)]) := by
    simpa only [EqTokenBody.test,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,zero] using cmp
  exact cmp'.tail (.simple (.brIfFalse rfl))

/-- At count the same test emits the actual break of the outer block. -/
theorem eq_token_test_finish (s : StoreRecord) (f : Frame) (count : Nat)
    (savedCursor : f.locs[2]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedCount : f.locs[1]? = some (.int32 (BitVec.ofNat 32 count))) :
    ReduceTrans (s,f,toEList EqTokenBody.test) (s,f,[.basic (.br 1)]) := by
  have cmp := reduceTrans_append (local_ge_execution s f 2 1 (BitVec.ofNat 32 count)
    (BitVec.ofNat 32 count) savedCursor savedCount) [.basic (.brIf 1)]
  have one : wasmBool (!(decide ((BitVec.ofNat 32 count).toNat < (BitVec.ofNat 32 count).toNat))) = (1 : I32) := by
    simp only [Nat.lt_irrefl,decide_false]
    rfl
  have cmp' : ReduceTrans (s,f,toEList EqTokenBody.test) (s,f,[const32 1,.basic (.brIf 1)]) := by
    simpa only [EqTokenBody.test,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,one] using cmp
  exact cmp'.tail (.simple (.brIfTrue (by decide)))

/-- Original increment/local assignment, retaining the actual loop branch. -/
theorem eq_token_advance_execution (s : StoreRecord) (f : Frame) (i : Nat)
    (savedCursor : f.locs[2]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 2 < f.locs.length) :
    ReduceTrans (s,f,toEList EqTokenBody.advance)
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (i+1))),[.basic (.br 0)]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setLocal 2)
  let branch : AdministrativeInstruction := .basic (.br 0)
  have h1 : ReduceTuple (s,f,toEList EqTokenBody.advance)
      (s,f,[const32 (BitVec.ofNat 32 i),const32 1,add,put,branch]) := by
    simpa only [ReduceTuple,EqTokenBody.advance,toEList,const32,add,put,branch,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal savedCursor) [const32 1,add,put,branch]
  have addition : BitVec.ofNat 32 i+1 = BitVec.ofNat 32 (i+1) := by
    change BitVec.ofNat 32 i+BitVec.ofNat 32 1 = _
    exact (BitVec.ofNat_add i 1).symm
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 i),const32 1,add,put,branch])
      (s,f,[const32 (BitVec.ofNat 32 (i+1)),put,branch]) := by
    simpa only [ReduceTuple,add,put,branch,addition,List.cons_append,List.nil_append] using
      reduce_append (add_step s f (BitVec.ofNat 32 i) 1) [put,branch]
  have h3 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (i+1)),put,branch])
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (i+1))),[branch]) := by
    simpa only [ReduceTuple,const32,put,List.cons_append,List.nil_append] using
      reduce_append (Reduce.setLocal (s := s) (f := f) (f' := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (i+1)))) (i := 2) (v := .int32 (BitVec.ofNat 32 (i+1))) rfl locals rfl) [branch]
  exact .tail (.tail (.tail .refl h1) h2) h3

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.eq_token_test_continue

#print axioms SectorLisp.WasmBridge.eq_token_test_finish

#print axioms SectorLisp.WasmBridge.eq_token_advance_execution
