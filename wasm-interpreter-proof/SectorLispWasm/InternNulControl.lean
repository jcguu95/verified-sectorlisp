import SectorLispWasm.InternControl

namespace SectorLisp.WasmBridge
open Wasm

/-- The actual name cursor load/eqz/br_if, with the real finite memory byte. -/
theorem intern_nul_test (s : StoreRecord) (f : Frame) (m : Memory) (offset : Nat)
    (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (fits : offset < 4294967296) (room : offset+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList InternBody.nulTest)
      (s,f,if memoryView m.data offset=0 then [.basic (.br 1)] else []) := by
  let byte := memoryView m.data offset
  let load : AdministrativeInstruction := .basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)
  let test : AdministrativeInstruction := .basic (.testop .i32 .eqz)
  let branch : AdministrativeInstruction := .basic (.brIf 1)
  have address : (BitVec.ofNat 32 offset).toNat=offset := Nat.mod_eq_of_lt fits
  have read : ReduceTuple (s,f,toEList InternBody.nulTest)
      (s,f,[const32 (BitVec.ofNat 32 offset),load,test,branch]) :=
    reduce_append (Reduce.getLocal saved) [load,test,branch]
  have loaded : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 offset),load,test,branch])
      (s,f,[const32 (extendedByte byte),test,branch]) := by
    simpa only [ReduceTuple,address,load,byte,List.cons_append,List.nil_append] using
      reduce_append (load_byte_step s f m (BitVec.ofNat 32 offset) binding found (by rw [address]; exact room)) [test,branch]
  have zero : extendedByte byte=BitVec.ofNat 32 0 ↔ byte=0 := by
    constructor
    · intro h; exact extended_byte_injective byte 0 h
    · intro h; rw [h]; rfl
  have value : Int.ieqz (extendedByte byte)=decide (byte=0) := by
    have normalized : Int.ieqz (extendedByte byte) = decide (extendedByte byte=BitVec.ofNat 32 0) := by
      by_cases z : extendedByte byte=BitVec.ofNat 32 0
      · rw [z]; rfl
      · have flip := Ne.symm z
        simp [Int.ieqz,Int.ieq,Int.zero,z,flip]
    simp only [normalized,zero]
  have tested : ReduceTuple (s,f,[const32 (extendedByte byte),test,branch])
      (s,f,[const32 (wasmBool (decide (byte=0))),branch]) := by
    simpa only [ReduceTuple,test,value,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c := extendedByte byte))) [branch]
  have path : ReduceTrans (s,f,toEList InternBody.nulTest)
      (s,f,[const32 (wasmBool (decide (byte=0))),branch]) := .tail (.tail (.tail .refl read) loaded) tested
  by_cases empty : byte=0
  · have take : ReduceTuple (s,f,[const32 (wasmBool (decide (byte=0))),branch])
        (s,f,[.basic (.br 1)]) := by
      rw [show decide (byte=0)=true from decide_eq_true empty]
      change Reduce s f [const32 1,.basic (.brIf 1)] s f [.basic (.br 1)]
      exact .simple (.brIfTrue (by decide))
    simpa only [ReduceTrans,ReduceTuple,byte,empty,ite_true] using path.tail take
  · have skip : ReduceTuple (s,f,[const32 (wasmBool (decide (byte=0))),branch]) (s,f,[]) := by
      rw [show decide (byte=0)=false from decide_eq_false empty]
      change Reduce s f [const32 0,.basic (.brIf 1)] s f []
      exact .simple (.brIfFalse rfl)
    simpa only [ReduceTrans,ReduceTuple,byte,empty,ite_false] using path.tail skip

/-- The actual name offset increment and branch, retaining every other local. -/
theorem intern_name_advance (s : StoreRecord) (f : Frame) (i : Nat)
    (savedCursor : f.locs[2]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 2 < f.locs.length) :
    ReduceTrans (s,f,toEList InternBody.nameAdvance)
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (i+1))),[.basic (.br 0)]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setLocal 2)
  let branch : AdministrativeInstruction := .basic (.br 0)
  have h1 : ReduceTuple (s,f,toEList InternBody.nameAdvance)
      (s,f,[const32 (BitVec.ofNat 32 i),const32 1,add,put,branch]) := by
    simpa only [ReduceTuple,InternBody.nameAdvance,toEList,const32,add,put,branch,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using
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


def internNulInstruction : AdministrativeInstruction := .basic (.loop (.result none) InternBody.nulBody)
def internNulLabel (code : List AdministrativeInstruction) : AdministrativeInstruction :=
  .label 0 [internNulInstruction] code
def internNulCode (code : List AdministrativeInstruction) : List AdministrativeInstruction :=
  [.label 0 [] [internNulLabel code]]

/-- Lift a pure reduction into the two real NUL-loop labels. -/
theorem intern_nul_context {s s' : StoreRecord} {f f' : Frame} {es es' : List AdministrativeInstruction}
    (run : ReduceTrans (s,f,es) (s',f',es')) :
    ReduceTrans (s,f,internNulCode es) (s',f',internNulCode es') := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,[internNulLabel u.2.2])
        (v.1,v.2.1,[internNulLabel v.2.2]) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | @tail u v huv step ih =>
      rcases u with ⟨su,fu,eu⟩
      rcases v with ⟨sv,fv,ev⟩
      have nested : ReduceTuple (su,fu,[internNulLabel eu]) (sv,fv,[internNulLabel ev]) :=
        Reduce.label eu ev 1 (.rec_ [] 0 [internNulInstruction] (.base [] []) []) step
          (by simp [internNulLabel,lfilled,lfill,constList]) (by simp [internNulLabel,lfilled,lfill,constList])
      exact .tail ih nested
  exact reduceTrans_label_context (lift run) 0

/-- The actual back branch reopens the original byte-walking loop. -/
theorem intern_nul_repeat (s : StoreRecord) (f : Frame) :
    ReduceTrans (s,f,internNulCode [.basic (.br 0)])
      (s,f,internNulCode (toEList InternBody.nulBody)) := by
  have branch : Reduce s f [internNulLabel [.basic (.br 0)]] s f [internNulInstruction] :=
    .simple (.br (vs := []) (n := 0) (es := [internNulInstruction]) 0 (.base [] []) rfl rfl
      (by simp [internNulLabel,lfilled,lfill,constList]))
  have reopen : Reduce s f [internNulInstruction] s f [internNulLabel (toEList InternBody.nulBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have first : ReduceTuple (s,f,internNulCode [.basic (.br 0)])
      (s,f,[.label 0 [] [internNulInstruction]]) := reduce_label_context branch 0
  have second : ReduceTuple (s,f,[.label 0 [] [internNulInstruction]])
      (s,f,internNulCode (toEList InternBody.nulBody)) := reduce_label_context reopen 0
  exact .tail (.tail .refl first) second

/-- NUL takes br1 through both real labels, discarding the unexecuted increment. -/
theorem intern_nul_exit (s : StoreRecord) (f : Frame) (rest : List AdministrativeInstruction) :
    Reduce s f (internNulCode ([.basic (.br 1)] ++ rest)) s f [] := by
  exact .simple (.br (vs := []) (n := 0) (es := []) 1
    (.rec_ [] 0 [internNulInstruction] (.base [] rest) []) rfl rfl
    (by simp [internNulCode,internNulLabel,lfilled,lfill,constList]))

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.intern_nul_test

#print axioms SectorLisp.WasmBridge.intern_name_advance

#print axioms SectorLisp.WasmBridge.intern_nul_context

#print axioms SectorLisp.WasmBridge.intern_nul_repeat

#print axioms SectorLisp.WasmBridge.intern_nul_exit
