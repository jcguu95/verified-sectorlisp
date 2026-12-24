import SectorLispWasm.InternCopyBytes

namespace SectorLisp.WasmBridge
open Wasm

/-- The actual copy-loop count test uses the original local1/local0 words. -/
theorem intern_copy_test (s : StoreRecord) (f : Frame) (i length : Nat)
    (savedI : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i)))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 length)))
    (iFits : i < 4294967296) (lengthFits : length < 4294967296) :
    ReduceTrans (s,f,toEList InternBody.copyTest)
      (s,f,if i < length then [] else [.basic (.br 1)]) := by
  have cmp := reduceTrans_append (local_ge_execution s f 1 0 (BitVec.ofNat 32 i)
    (BitVec.ofNat 32 length) savedI savedLength) [.basic (.brIf 1)]
  have iNat : (BitVec.ofNat 32 i).toNat=i := Nat.mod_eq_of_lt iFits
  have lengthNat : (BitVec.ofNat 32 length).toNat=length := Nat.mod_eq_of_lt lengthFits
  by_cases before : i < length
  · have zero : wasmBool (Bool.not (decide ((BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 length).toNat)))=(0:I32) := by
      rw [iNat,lengthNat]; simp only [before,decide_true]; rfl
    have start : ReduceTrans (s,f,toEList InternBody.copyTest) (s,f,[const32 0,.basic (.brIf 1)]) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.copyTest,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,zero] using cmp
    simpa only [ReduceTrans,ReduceTuple,before,ite_true] using start.tail (show ReduceTuple (s,f,[const32 0,.basic (.brIf 1)]) (s,f,[]) from .simple (.brIfFalse rfl))
  · have one : wasmBool (Bool.not (decide ((BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 length).toNat)))=(1:I32) := by
      rw [iNat,lengthNat]; rw [show decide (i<length)=false from decide_eq_false before]; rfl
    have start : ReduceTrans (s,f,toEList InternBody.copyTest) (s,f,[const32 1,.basic (.brIf 1)]) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.copyTest,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,one] using cmp
    simpa only [ReduceTrans,ReduceTuple,before,ite_false] using start.tail (show ReduceTuple (s,f,[const32 1,.basic (.brIf 1)]) (s,f,[.basic (.br 1)]) from .simple (.brIfTrue (by decide)))

def internCopyInstruction : AdministrativeInstruction := .basic (.loop (.result none) InternBody.copyBody)
def internCopyLabel (code : List AdministrativeInstruction) : AdministrativeInstruction :=
  .label 0 [internCopyInstruction] code
def internCopyCode (code : List AdministrativeInstruction) : List AdministrativeInstruction :=
  [.label 0 [] [internCopyLabel code]]

/-- Lift a pure reduction into the two real NUL-loop labels. -/
theorem intern_copy_context {s s' : StoreRecord} {f f' : Frame} {es es' : List AdministrativeInstruction}
    (run : ReduceTrans (s,f,es) (s',f',es')) :
    ReduceTrans (s,f,internCopyCode es) (s',f',internCopyCode es') := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,[internCopyLabel u.2.2])
        (v.1,v.2.1,[internCopyLabel v.2.2]) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | @tail u v huv step ih =>
      rcases u with ⟨su,fu,eu⟩
      rcases v with ⟨sv,fv,ev⟩
      have nested : ReduceTuple (su,fu,[internCopyLabel eu]) (sv,fv,[internCopyLabel ev]) :=
        Reduce.label eu ev 1 (.rec_ [] 0 [internCopyInstruction] (.base [] []) []) step
          (by simp [internCopyLabel,lfilled,lfill,constList]) (by simp [internCopyLabel,lfilled,lfill,constList])
      exact .tail ih nested
  exact reduceTrans_label_context (lift run) 0

/-- The actual back branch reopens the original byte-walking loop. -/
theorem intern_copy_repeat (s : StoreRecord) (f : Frame) :
    ReduceTrans (s,f,internCopyCode [.basic (.br 0)])
      (s,f,internCopyCode (toEList InternBody.copyBody)) := by
  have branch : Reduce s f [internCopyLabel [.basic (.br 0)]] s f [internCopyInstruction] :=
    .simple (.br (vs := []) (n := 0) (es := [internCopyInstruction]) 0 (.base [] []) rfl rfl
      (by simp [internCopyLabel,lfilled,lfill,constList]))
  have reopen : Reduce s f [internCopyInstruction] s f [internCopyLabel (toEList InternBody.copyBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have first : ReduceTuple (s,f,internCopyCode [.basic (.br 0)])
      (s,f,[.label 0 [] [internCopyInstruction]]) := reduce_label_context branch 0
  have second : ReduceTuple (s,f,[.label 0 [] [internCopyInstruction]])
      (s,f,internCopyCode (toEList InternBody.copyBody)) := reduce_label_context reopen 0
  exact .tail (.tail .refl first) second

/-- NUL takes br1 through both real labels, discarding the unexecuted increment. -/
theorem intern_copy_exit (s : StoreRecord) (f : Frame) (rest : List AdministrativeInstruction) :
    Reduce s f (internCopyCode ([.basic (.br 1)] ++ rest)) s f [] := by
  exact .simple (.br (vs := []) (n := 0) (es := []) 1
    (.rec_ [] 0 [internCopyInstruction] (.base [] rest) []) rfl rfl
    (by simp [internCopyCode,internCopyLabel,lfilled,lfill,constList]))

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.intern_copy_test

#print axioms SectorLisp.WasmBridge.intern_copy_context

#print axioms SectorLisp.WasmBridge.intern_copy_repeat

#print axioms SectorLisp.WasmBridge.intern_copy_exit
