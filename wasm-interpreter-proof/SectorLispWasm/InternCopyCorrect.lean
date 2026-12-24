import SectorLispWasm.InternCopyControl
import SectorLispWasm.InternCopyMemory

namespace SectorLisp.WasmBridge
open Wasm

/-- Every actual copy iteration is constructed by induction on the remaining source bytes.
Disjoint scratch and destination retain the next source byte; no child execution is assumed. -/
theorem intern_copy_loop_correct (s : StoreRecord) (f : Frame) (m : Memory) (offset scratch i length : Nat)
    (bytes : List X86.Byte) (g : Global)
    (savedOffset : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedI : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i)))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 length))) (locals : 2 < f.locs.length)
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (stored : TokenStored m (scratch+i) bytes) (remaining : i+bytes.length=length)
    (lengthFits : length < 4294967296) (targetFits : offset+length < 4294967296)
    (sourceFits : scratch+length < 4294967296) (room : offset+length ≤ lengthMem m)
    (disjoint : offset+length ≤ scratch) :
    ReduceTrans (s,f,internCopyCode (toEList InternBody.copyBody))
      (internMemoryStore s (internCopyMemory m (offset+i) bytes),
        setLocalFrame f 1 (.int32 (BitVec.ofNat 32 length)),[]) := by
  induction bytes generalizing s f m i with
  | nil =>
    have equal : i=length := by simpa only [List.length_nil,Nat.add_zero] using remaining
    have test := intern_copy_test s f i length savedI savedLength (by omega) lengthFits
    simp only [equal,Nat.lt_irrefl,ite_false] at test
    let rest := toEList (InternBody.copyStore ++ InternBody.builtinAdvance)
    have body : ReduceTrans (s,f,toEList InternBody.copyBody) (s,f,[.basic (.br 1)] ++ rest) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.copyBody,toEList,List.map_append,List.append_assoc,rest] using
        reduceTrans_append test rest
    have leave : ReduceTuple (s,f,internCopyCode ([.basic (.br 1)] ++ rest)) (s,f,[]) := intern_copy_exit s f rest
    have run := (intern_copy_context body).tail leave
    have localSame := setLocalFrame_saved f 1 (.int32 (BitVec.ofNat 32 length)) (by omega)
      (by simpa only [equal] using savedI)
    simpa only [ReduceTrans,ReduceTuple,internCopyMemory,internMemoryStore_same s m memoryLookup,localSame] using run
  | cons byte bytes ih =>
    have before : i < length := by simp only [List.length_cons] at remaining; omega
    have test := intern_copy_test s f i length savedI savedLength (by omega) lengthFits
    simp only [before,ite_true] at test
    have store := intern_copy_byte s f m offset scratch i g savedOffset savedI binding found value memoryBinding memoryLookup
      (by omega) (by omega) (by omega) (by have capacity:=stored.capacity; simp only [List.length_cons] at capacity; omega)
    have head : memoryView m.data (scratch+i)=byte := stored.head
    rw [head] at store
    let m1 := byteMemory m (offset+i) byte
    let s1 := internMemoryStore s m1
    let next := setLocalFrame f 1 (.int32 (BitVec.ofNat 32 (i+1)))
    have afterTest : ReduceTrans (s,f,toEList InternBody.copyBody)
        (s,f,toEList (InternBody.copyStore ++ InternBody.builtinAdvance)) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.copyBody,toEList,List.map_append,List.append_assoc,List.nil_append] using
        reduceTrans_append test (toEList (InternBody.copyStore ++ InternBody.builtinAdvance))
    have afterStore : ReduceTrans (s,f,toEList InternBody.copyBody) (s1,f,toEList InternBody.builtinAdvance) := by
      simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,s1,m1] using
        afterTest.trans (reduceTrans_append store (toEList InternBody.builtinAdvance))
    have advance := intern_builtin_advance s1 f i savedI (by omega)
    have iteration : ReduceTrans (s,f,toEList InternBody.copyBody) (s1,next,[.basic (.br 0)]) :=
      afterStore.trans advance
    have repeatRun := (intern_copy_context iteration).trans (intern_copy_repeat s1 next)
    have nextI : next.locs[1]? = some (.int32 (BitVec.ofNat 32 (i+1))) := by
      simpa only [next,setLocalFrame] using List.getElem?_set_self (by omega : 1 < f.locs.length)
    have nextOffset : next.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
      simpa only [next,setLocalFrame_other _ 1 2 _ (by decide)] using savedOffset
    have nextLength : next.locs[0]? = some (.int32 (BitVec.ofNat 32 length)) := by
      simpa only [next,setLocalFrame_other _ 1 0 _ (by decide)] using savedLength
    have tailStored : TokenStored m1 (scratch+(i+1)) bytes := by
      simpa only [m1,Nat.add_assoc] using
        (stored.storeBefore (offset+i) byte (by omega) (by omega)).tail
    have memory1 : s1.mems[0]? = some m1 := internMemoryStore_lookup s m m1 memoryLookup
    have length1 : lengthMem m1=lengthMem m := byteMemory_length m (offset+i) byte (by omega)
    have tailRun := ih s1 next m1 (i+1) nextOffset nextI nextLength (by simpa [next,setLocalFrame] using locals)
      binding found memoryBinding memory1 tailStored (by simp only [List.length_cons] at remaining; omega) (by rw [length1]; exact room)
    have run := repeatRun.trans tailRun
    simpa only [ReduceTrans,ReduceTuple,s1,m1,next,internCopyMemory,internMemoryStore_twice,setLocalFrame,List.set_set,
      Nat.add_assoc,Nat.add_comm 1 i] using run

/-- Execute the actual block/loop opening and complete name-copy loop from cursor0. -/
theorem intern_copy_correct (s : StoreRecord) (f : Frame) (m : Memory) (offset scratch : Nat)
    (bytes : List X86.Byte) (g : Global)
    (savedOffset : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedI : f.locs[1]? = some (.int32 (BitVec.ofNat 32 0)))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 bytes.length))) (locals : 2 < f.locs.length)
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (stored : TokenStored m scratch bytes) (lengthFits : bytes.length < 4294967296)
    (targetFits : offset+bytes.length < 4294967296) (sourceFits : scratch+bytes.length < 4294967296)
    (room : offset+bytes.length ≤ lengthMem m) (disjoint : offset+bytes.length ≤ scratch) :
    ReduceTrans (s,f,toEList InternBody.copyLoop)
      (internMemoryStore s (internCopyMemory m offset bytes),
        setLocalFrame f 1 (.int32 (BitVec.ofNat 32 bytes.length)),[]) := by
  have enter : ReduceTuple (s,f,toEList InternBody.copyLoop) (s,f,[.label 0 [] [internCopyInstruction]]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have loop : Reduce s f [internCopyInstruction] s f [internCopyLabel (toEList InternBody.copyBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have openLoop : ReduceTuple (s,f,[.label 0 [] [internCopyInstruction]])
      (s,f,internCopyCode (toEList InternBody.copyBody)) := reduce_label_context loop 0
  have entry : ReduceTrans (s,f,toEList InternBody.copyLoop)
      (s,f,internCopyCode (toEList InternBody.copyBody)) := .tail (.tail .refl enter) openLoop
  have run := intern_copy_loop_correct s f m offset scratch 0 bytes.length bytes g savedOffset savedI savedLength locals
    binding found value memoryBinding memoryLookup (by simpa only [Nat.add_zero] using stored) (by simp) lengthFits
    targetFits sourceFits room disjoint
  simpa only [ReduceTrans,ReduceTuple,Nat.add_zero] using entry.trans run

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_copy_loop_correct
#print axioms SectorLisp.WasmBridge.intern_copy_correct
