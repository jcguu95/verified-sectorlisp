import SectorLispWasm.InternFinish

namespace SectorLisp.WasmBridge
open Wasm

theorem internCreatedMemory_length (m : Memory) (offset : Nat) (bytes : List X86.Byte)
    (room : offset+bytes.length+1 ≤ lengthMem m) :
    lengthMem (internCreatedMemory m offset bytes)=lengthMem m := by
  have length := internCopyMemory_length m offset bytes (by omega)
  exact (byteMemory_length _ _ _ (by rw [length]; exact room)).trans length

/-- The entire name and terminating NUL affect only their precise destination interval. -/
theorem internCreatedMemory_outside (m : Memory) (offset : Nat) (bytes : List X86.Byte)
    (room : offset+bytes.length+1 ≤ lengthMem m) (index : Nat)
    (outside : index < offset ∨ offset+bytes.length+1 ≤ index) :
    memoryView (internCreatedMemory m offset bytes).data index=memoryView m.data index := by
  have length := internCopyMemory_length m offset bytes (by omega)
  have nulRoom : offset+bytes.length+1 ≤ lengthMem (internCopyMemory m offset bytes) := by rw [length]; exact room
  rw [internCreatedMemory,byteMemory_view _ _ _ nulRoom]
  have away : index≠offset+bytes.length := by omega
  simp only [away,ite_false]
  exact internCopyMemory_outside m offset bytes (by omega) index (by omega)

/-- Disjoint scratch retains the complete source token through copy and NUL store. -/
theorem TokenStored.created {m : Memory} {scratch : Nat} {bytes : List X86.Byte}
    (stored : TokenStored m scratch bytes) (offset : Nat)
    (room : offset+bytes.length+1 ≤ lengthMem m) (disjoint : offset+bytes.length+1≤scratch) :
    TokenStored (internCreatedMemory m offset bytes) scratch bytes := by
  refine ⟨?_,?_⟩
  · intro i byte found
    rw [internCreatedMemory_outside m offset bytes room (scratch+i) (Or.inr (by omega))]
    exact stored.bytes i byte found
  · rw [internCreatedMemory_length m offset bytes room]; exact stored.capacity

/-- Complete actual native copy/NUL/frontier tail and original caller return.
All machine fragments are supplied by proofs, with no body/callee execution premise. -/
theorem intern_new_tail_correct (s : StoreRecord) (caller f : Frame) (m : Memory) (offset scratch : Nat)
    (bytes : List X86.Byte) (g frontier : Global)
    (savedOffset : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedI : f.locs[1]? = some (.int32 (BitVec.ofNat 32 0)))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 bytes.length)))
    (savedEnd : f.locs[3]? = some (.int32 (BitVec.ofNat 32 (offset+bytes.length+1)))) (locals : 2 < f.locs.length)
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (frontierBinding : f.inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (stored : TokenStored m scratch bytes) (targetFits : offset+bytes.length < 4294967296)
    (sourceFits : scratch+bytes.length < 4294967296) (room : offset+bytes.length+1 ≤ lengthMem m)
    (disjoint : offset+bytes.length+1 ≤ scratch) :
    ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList (InternBody.copyLoop ++ InternBody.finish))]])
      (writeGlobal (internMemoryStore s (internCreatedMemory m offset bytes)) 2 frontier
        (.int32 (BitVec.ofNat 32 (offset+bytes.length+1))),caller,[const32 (BitVec.ofNat 32 offset)]) := by
  let m1 := internCopyMemory m offset bytes
  let s1 := internMemoryStore s m1
  let ready := setLocalFrame f 1 (.int32 (BitVec.ofNat 32 bytes.length))
  have copy := intern_copy_correct s f m offset scratch bytes g savedOffset savedI savedLength locals binding found value
    memoryBinding memoryLookup stored (by omega) targetFits sourceFits (by omega) (by omega)
  have copied : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList (InternBody.copyLoop ++ InternBody.finish))]])
      (s1,caller,[.local 1 ready [.label 1 [] (toEList InternBody.finish)]]) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,m1,s1,ready] using
      reduceTrans_native_context (reduceTrans_append copy (toEList InternBody.finish)) caller 1
  have length : lengthMem m1=lengthMem m := internCopyMemory_length m offset bytes (by omega)
  have offsetSaved : ready.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
    simpa only [ready,setLocalFrame_other _ 1 2 _ (by decide)] using savedOffset
  have lengthSaved : ready.locs[0]? = some (.int32 (BitVec.ofNat 32 bytes.length)) := by
    simpa only [ready,setLocalFrame_other _ 1 0 _ (by decide)] using savedLength
  have endSaved : ready.locs[3]? = some (.int32 (BitVec.ofNat 32 (offset+bytes.length+1))) := by
    simpa only [ready,setLocalFrame_other _ 1 3 _ (by decide)] using savedEnd
  have finish := intern_finish_correct s1 ready m1 offset bytes.length frontier offsetSaved lengthSaved endSaved memoryBinding
    (internMemoryStore_lookup s m m1 memoryLookup) frontierBinding frontierLookup targetFits (by rw [length]; exact room)
  let s2 := writeGlobal (internMemoryStore s (internCreatedMemory m offset bytes)) 2 frontier
    (.int32 (BitVec.ofNat 32 (offset+bytes.length+1)))
  have finished : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList (InternBody.copyLoop ++ InternBody.finish))]])
      (s2,caller,[.local 1 ready [.label 1 [] [const32 (BitVec.ofNat 32 offset)]]]) := by
    simpa only [ReduceTrans,ReduceTuple,s1,m1,s2,internCreatedMemory,internMemoryStore_twice] using
      copied.trans (reduceTrans_native_context finish caller 1)
  have labelReturn : ReduceTuple (s2,caller,[.local 1 ready [.label 1 [] [const32 (BitVec.ofNat 32 offset)]]])
      (s2,caller,[.local 1 ready [const32 (BitVec.ofNat 32 offset)]]) :=
    Reduce.local (.simple (.labelConst rfl))
  have callerReturn : ReduceTuple (s2,caller,[.local 1 ready [const32 (BitVec.ofNat 32 offset)]])
      (s2,caller,[const32 (BitVec.ofNat 32 offset)]) := .simple (.localConst rfl rfl)
  exact (finished.tail labelReturn).tail callerReturn

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.internCreatedMemory_length
#print axioms SectorLisp.WasmBridge.internCreatedMemory_outside
#print axioms SectorLisp.WasmBridge.TokenStored.created
#print axioms SectorLisp.WasmBridge.intern_new_tail_correct
