import SectorLispWasm.InternNulControl

namespace SectorLisp.WasmBridge
open Wasm

/-- Reassigning the saved local is the exact original frame. -/
theorem setLocalFrame_saved (f : Frame) (k : Nat) (v : Wasm.Value)
    (bound : k < f.locs.length) (saved : f.locs[k]? = some v) :
    setLocalFrame f k v = f := by
  have actual : f.locs[k]=v := by
    simpa only [List.getElem?_eq_getElem bound,Option.some.injEq] using saved
  have same : f.locs.set k v=f.locs := by rw [←actual]; exact List.set_getElem_self bound
  cases f
  simp_all only [setLocalFrame]

/-- Full finite byte walk to the first NUL, by source-name induction.
Every load, local increment, back branch and both exit labels are constructed. -/
theorem intern_nul_loop_correct (s : StoreRecord) (f : Frame) (m : Memory) (offset : Nat)
    (name : List X86.Byte) (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (locals : 2 < f.locs.length) (binding : f.inst.memory[0]? = some 0)
    (found : s.mems[0]? = some m) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte≠0) (atom : offset+name.length < 32768)
    (room : offset+name.length+1 ≤ lengthMem m) :
    ReduceTrans (s,f,internNulCode (toEList InternBody.nulBody))
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (offset+name.length))),[]) := by
  induction name generalizing offset f with
  | nil =>
    have nul : memoryView m.data offset=0 := by simpa only [List.length_nil,Nat.add_zero] using stored.nul
    have test := intern_nul_test s f m offset saved binding found (by simp only [List.length_nil] at atom; omega)
      (by simp only [List.length_nil] at room; omega)
    simp only [nul,ite_true] at test
    have body : ReduceTrans (s,f,toEList InternBody.nulBody)
        (s,f,[.basic (.br 1)] ++ toEList InternBody.nameAdvance) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.nulBody,toEList,List.map_append] using
        reduceTrans_append test (toEList InternBody.nameAdvance)
    have leave : ReduceTuple (s,f,internNulCode ([.basic (.br 1)] ++ toEList InternBody.nameAdvance)) (s,f,[]) :=
      intern_nul_exit s f (toEList InternBody.nameAdvance)
    have done := (intern_nul_context body).tail leave
    simpa only [ReduceTrans,ReduceTuple,List.length_nil,Nat.add_zero,setLocalFrame_saved f 2 _ locals saved] using done
  | cons byte name ih =>
    have test := intern_nul_test s f m offset saved binding found (by simp only [List.length_cons] at atom; omega)
      (by simp only [List.length_cons] at room; omega)
    have notNul : memoryView m.data offset≠0 := by rw [stored.head]; exact nonzero byte (by simp)
    simp only [notNul,ite_false] at test
    have prepare : ReduceTrans (s,f,toEList InternBody.nulBody) (s,f,toEList InternBody.nameAdvance) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.nulBody,toEList,List.map_append,List.nil_append] using
        reduceTrans_append test (toEList InternBody.nameAdvance)
    let next := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (offset+1)))
    have advance := intern_name_advance s f offset saved locals
    have iteration : ReduceTrans (s,f,toEList InternBody.nulBody) (s,next,[.basic (.br 0)]) :=
      prepare.trans advance
    have repeatRun := (intern_nul_context iteration).trans (intern_nul_repeat s next)
    have nextSaved : next.locs[2]? = some (.int32 (BitVec.ofNat 32 (offset+1))) := by
      simpa only [next,setLocalFrame] using List.getElem?_set_self locals
    have tailRun := ih next (offset+1) nextSaved (by simpa [next,setLocalFrame] using locals)
      binding stored.tail (by intro b hb; exact nonzero b (by simp [hb]))
      (by simp only [List.length_cons] at atom; omega) (by simp only [List.length_cons] at room; omega)
    have run := repeatRun.trans tailRun
    simpa only [ReduceTrans,ReduceTuple,next,setLocalFrame,List.set_set,List.length_cons,Nat.add_assoc,
      Nat.add_comm 1 name.length] using run

/-- Execute the actual block/loop opening and complete NUL walk, retaining the whole store. -/
theorem intern_nul_correct (s : StoreRecord) (f : Frame) (m : Memory) (offset : Nat)
    (name : List X86.Byte) (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (locals : 2 < f.locs.length) (binding : f.inst.memory[0]? = some 0)
    (found : s.mems[0]? = some m) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte≠0) (atom : offset+name.length < 32768)
    (room : offset+name.length+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList InternBody.nulLoop)
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (offset+name.length))),[]) := by
  have enter : ReduceTuple (s,f,toEList InternBody.nulLoop) (s,f,[.label 0 [] [internNulInstruction]]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have openLoop : Reduce s f [internNulInstruction] s f [internNulLabel (toEList InternBody.nulBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have opened : ReduceTuple (s,f,[.label 0 [] [internNulInstruction]])
      (s,f,internNulCode (toEList InternBody.nulBody)) := reduce_label_context openLoop 0
  have opening : ReduceTrans (s,f,toEList InternBody.nulLoop)
      (s,f,internNulCode (toEList InternBody.nulBody)) := .tail (.tail .refl enter) opened
  exact opening.trans (intern_nul_loop_correct s f m offset name saved locals binding found stored nonzero atom room)

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.setLocalFrame_saved
#print axioms SectorLisp.WasmBridge.intern_nul_loop_correct
#print axioms SectorLisp.WasmBridge.intern_nul_correct
