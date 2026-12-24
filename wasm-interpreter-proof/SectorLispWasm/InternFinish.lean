import SectorLispWasm.InternNewGuard

namespace SectorLisp.WasmBridge
open Wasm

def internCreatedMemory (m : Memory) (offset : Nat) (bytes : List X86.Byte) : Memory :=
  byteMemory (internCopyMemory m offset bytes) (offset+bytes.length) 0

/-- The complete copied spelling and final NUL establish a real represented name. -/
theorem intern_created_name (m : Memory) (offset : Nat) (bytes : List X86.Byte)
    (room : offset+bytes.length+1 ≤ lengthMem m) : NameStored (internCreatedMemory m offset bytes) offset bytes := by
  have copyRoom : offset+bytes.length ≤ lengthMem m := by omega
  have length := internCopyMemory_length m offset bytes copyRoom
  have nulRoom : offset+bytes.length+1 ≤ lengthMem (internCopyMemory m offset bytes) := by rw [length]; exact room
  refine ⟨?_,?_⟩
  · intro i byte found
    have bound : i < bytes.length := List.getElem?_eq_some_iff.mp found |>.1
    have different : offset+i ≠ offset+bytes.length := by omega
    rw [internCreatedMemory,byteMemory_view _ _ _ nulRoom]
    simp only [different,ite_false]
    exact internCopyMemory_bytes m offset bytes copyRoom i byte found
  · rw [internCreatedMemory,byteMemory_view _ _ _ nulRoom]; simp only [ite_true]

/-- The actual final store8 NUL, frontier assignment and returned symbol offset. -/
theorem intern_finish_correct (s : StoreRecord) (f : Frame) (m : Memory) (offset length : Nat) (frontier : Global)
    (savedOffset : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 length)))
    (savedEnd : f.locs[3]? = some (.int32 (BitVec.ofNat 32 (offset+length+1))))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (frontierBinding : f.inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (fits : offset+length < 4294967296) (room : offset+length+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList InternBody.finish)
      (writeGlobal (internMemoryStore s (byteMemory m (offset+length) 0)) 2 frontier
        (.int32 (BitVec.ofNat 32 (offset+length+1))),f,[const32 (BitVec.ofNat 32 offset)]) := by
  let address := BitVec.ofNat 32 offset+BitVec.ofNat 32 length
  let m1 := byteMemory m (offset+length) 0
  let s1 := internMemoryStore s m1
  let rest : List AdministrativeInstruction := [.basic (.getLocal 3),.basic (.setGlobal 2),.basic (.getLocal 2)]
  have addressNat : address.toNat=offset+length := by
    dsimp only [address]; rw [←BitVec.ofNat_add]; exact Nat.mod_eq_of_lt fits
  have computation := reduceTrans_append (eq_token_address s f 2 0 (BitVec.ofNat 32 offset)
    (BitVec.ofNat 32 length) savedOffset savedLength)
    ([const32 0,.basic (.store .i32 (some .i8) ⟨0,0,0⟩)] ++ rest)
  have bound : 0 < s.mems.length := by
    by_cases h : 0 < s.mems.length
    · exact h
    have empty := List.getElem?_eq_none (l := s.mems) (i := 0) (by omega)
    rw [memoryLookup] at empty; contradiction
  have zero : BitVec.ofNat 8 (0 : I32).toNat=(0 : Byte) := rfl
  have store : ReduceTuple (s,f,[const32 address,const32 0,.basic (.store .i32 (some .i8) ⟨0,0,0⟩)])
      (s1,f,[]) := by
    simpa only [ReduceTuple,addressNat,s1,m1,internMemoryStore,updSMem,updateListAt_eq_set _ _ _ bound,zero] using
      store_byte_step s f m address 0 memoryBinding memoryLookup (by rw [addressNat]; exact room)
  have wrappedStore : ReduceTuple
      (s,f,[const32 (BitVec.ofNat 32 offset+BitVec.ofNat 32 length)] ++
        ([const32 0,.basic (.store .i32 (some .i8) ⟨0,0,0⟩)] ++ rest)) (s1,f,rest) := by
    simpa only [ReduceTuple,List.cons_append,List.nil_append,address] using reduce_append store rest
  have stored : ReduceTrans (s,f,toEList InternBody.finish) (s1,f,rest) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.finish,toEList,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,rest,address,const32] using computation.tail wrappedStore
  have readEnd : ReduceTuple (s1,f,rest)
      (s1,f,[const32 (BitVec.ofNat 32 (offset+length+1)),.basic (.setGlobal 2),.basic (.getLocal 2)]) :=
    reduce_append (Reduce.getLocal savedEnd) [.basic (.setGlobal 2),.basic (.getLocal 2)]
  let s2 := writeGlobal s1 2 frontier (.int32 (BitVec.ofNat 32 (offset+length+1)))
  have put : ReduceTuple (s1,f,[const32 (BitVec.ofNat 32 (offset+length+1)),.basic (.setGlobal 2),.basic (.getLocal 2)])
      (s2,f,[.basic (.getLocal 2)]) :=
    reduce_append (global_write_step s1 f 2 2 frontier (.int32 (BitVec.ofNat 32 (offset+length+1)))
      frontierBinding frontierLookup) [.basic (.getLocal 2)]
  have result : ReduceTuple (s2,f,[.basic (.getLocal 2)]) (s2,f,[const32 (BitVec.ofNat 32 offset)]) :=
    Reduce.getLocal savedOffset
  exact ((stored.tail readEnd).tail put).tail result

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_created_name
#print axioms SectorLisp.WasmBridge.intern_finish_correct
