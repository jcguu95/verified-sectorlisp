import SectorLispWasm.EqTokenLoop

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual atom-space bound test, before any memory access. -/
theorem eq_token_bound_selection (s : StoreRecord) (f : Frame) (offset length : I32)
    (savedOffset : f.locs[0]? = some (.int32 offset)) (savedLength : f.locs[1]? = some (.int32 length)) :
    ReduceTrans (s,f,toEList EqTokenBody.boundCheck)
      (s,f,[.basic (.block (.result none) (if (offset+length).toNat < 32768 then [] else EqTokenBody.no))]) := by
  let rest : List AdministrativeInstruction := [const32 32768,.basic (.relop .i32 (.i (.ge .u))),
    .basic (.if_ (.result none) EqTokenBody.no [])]
  have start := reduceTrans_append (eq_token_address s f 0 1 offset length savedOffset savedLength) rest
  have comparison : appRelop (.i (.ge .u)) (.int32 (offset+length)) (.int32 32768) =
      !(decide ((offset+length).toNat < 32768)) := rfl
  have cmp : ReduceTuple (s,f,[const32 (offset+length)] ++ rest)
      (s,f,[const32 (wasmBool (!(decide ((offset+length).toNat < 32768)))),
        .basic (.if_ (.result none) EqTokenBody.no [])]) := by
    simpa only [ReduceTuple,const32,rest,comparison,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 (offset+length))
        (v2 := .int32 32768) (t := .i32) (op := .i (.ge .u)) rfl rfl rfl))
        [.basic (.if_ (.result none) EqTokenBody.no [])]
  have selected := (start.tail cmp).tail
    (boolean_if_step s f (!(decide ((offset+length).toNat < 32768))) EqTokenBody.no [])
  by_cases fits : (offset+length).toNat < 32768
  · simpa only [ReduceTrans,ReduceTuple,EqTokenBody.boundCheck,EqTokenBody.address,toEList,List.map_append,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,rest,const32,fits,decide_true,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true] using selected
  · simpa only [ReduceTrans,ReduceTuple,EqTokenBody.boundCheck,EqTokenBody.address,toEList,List.map_append,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,rest,const32,fits,decide_false,Bool.not_false,
      ite_true,ite_false] using selected

/-- The actual terminating-byte load selects its original if branch. -/
theorem eq_token_nul_selection (s : StoreRecord) (f : Frame) (m : Memory) (offset length : I32)
    (savedOffset : f.locs[0]? = some (.int32 offset)) (savedLength : f.locs[1]? = some (.int32 length))
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (room : (offset+length).toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList EqTokenBody.nulCheck)
      (s,f,[.basic (.block (.result none)
        (if memoryView m.data (offset+length).toNat = 0 then [] else EqTokenBody.no))]) := by
  let byte := memoryView m.data (offset+length).toNat
  let load : AdministrativeInstruction := .basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) EqTokenBody.no [])
  have address := reduceTrans_append (eq_token_address s f 0 1 offset length savedOffset savedLength) [load,branch]
  have loaded : ReduceTuple (s,f,[const32 (offset+length),load,branch])
      (s,f,[const32 (extendedByte byte),branch]) := by
    simpa only [ReduceTuple,load,List.cons_append,List.nil_append] using
      reduce_append (load_byte_step s f m (offset+length) binding found room) [branch]
  have loadedPath : ReduceTrans (s,f,toEList EqTokenBody.nulCheck)
      (s,f,[const32 (extendedByte byte),branch]) := by
    simpa only [ReduceTrans,ReduceTuple,EqTokenBody.nulCheck,EqTokenBody.address,toEList,List.map_append,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,load,branch,byte] using address.tail loaded
  change ReduceTrans (s,f,toEList EqTokenBody.nulCheck)
    (s,f,[.basic (.block (.result none) (if byte=0 then [] else EqTokenBody.no))])
  by_cases zero : byte=0
  · have value : extendedByte byte = (0 : I32) := by rw [zero]; rfl
    have select : ReduceTuple (s,f,[const32 (extendedByte byte),branch])
        (s,f,[.basic (.block (.result none) [])]) := by
      simpa only [ReduceTuple,const32,branch,value] using
        (Reduce.simple (ReduceSimple.ifFalse (n := (0 : I32)) (tf := .result none) (e1s := EqTokenBody.no) (e2s := []) rfl))
    simpa only [ReduceTrans,ReduceTuple,zero,ite_true] using loadedPath.tail select
  · have value : extendedByte byte ≠ (0 : I32) := by
      intro h
      have hn := congrArg BitVec.toNat h
      have hb := byte.isLt
      have bn : byte.toNat = 0 := by
        simpa [extendedByte,Nat.mod_eq_of_lt (show byte.toNat < 4294967296 by omega)] using hn
      exact zero (BitVec.eq_of_toNat_eq bn)
    have select : ReduceTuple (s,f,[const32 (extendedByte byte),branch])
        (s,f,[.basic (.block (.result none) EqTokenBody.no)]) := by
      simpa only [ReduceTuple,const32,branch] using
        (Reduce.simple (ReduceSimple.ifTrue (n := extendedByte byte) (tf := .result none)
          (e1s := EqTokenBody.no) (e2s := []) value))
    simpa only [ReduceTrans,ReduceTuple,zero,ite_false] using loadedPath.tail select

/-- Either failed precondition uses the actual early return through both labels. -/
theorem eq_token_no_return (s : StoreRecord) (caller f : Frame) (rest : List AdministrativeInstruction) :
    ReduceTrans (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EqTokenBody.no)] ++ rest)]])
      (s,caller,[const32 0]) := by
  have enter : Reduce s f [.basic (.block (.result none) EqTokenBody.no)]
      s f [.label 0 [] [const32 0,.basic .return_]] :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have entered : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EqTokenBody.no)] ++ rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] [const32 0,.basic .return_]] ++ rest)]]) := by
    simpa only [ReduceTuple] using reduce_native_context (reduce_append enter rest) caller 1
  have returned : ReduceTuple (s,caller,[.local 1 f [.label 1 []
      ([.label 0 [] [const32 0,.basic .return_]] ++ rest)]]) (s,caller,[const32 0]) := by
    exact Reduce.simple (ReduceSimple.return_ 2
      (.rec_ [] 1 [] (.rec_ [] 0 [] (.base [] []) rest) [])
      (by simp [constList,isConst,const32]) rfl (by simp [lfilled,lfill,constList,const32]))
  have path : ReduceTrans (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EqTokenBody.no)] ++ rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] [const32 0,.basic .return_]] ++ rest)]]) := .tail .refl entered
  exact path.tail returned

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.eq_token_bound_selection

#print axioms SectorLisp.WasmBridge.eq_token_nul_selection

#print axioms SectorLisp.WasmBridge.eq_token_no_return
