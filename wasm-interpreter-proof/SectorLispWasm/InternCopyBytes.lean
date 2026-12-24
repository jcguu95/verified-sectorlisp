import SectorLispWasm.InternSearch

namespace SectorLisp.WasmBridge
open Wasm

/-- Replace only the existing native memory0; all other store fields remain exact. -/
def internMemoryStore (s : StoreRecord) (m : Memory) : StoreRecord := {s with mems := s.mems.set 0 m}

theorem internMemoryStore_lookup (s : StoreRecord) (old m : Memory) (found : s.mems[0]? = some old) :
    (internMemoryStore s m).mems[0]? = some m := by
  have bound : 0 < s.mems.length := by
    by_cases h : 0 < s.mems.length
    · exact h
    have empty := List.getElem?_eq_none (l := s.mems) (i := 0) (by omega)
    rw [found] at empty; contradiction
  simpa only [internMemoryStore] using List.getElem?_set_self bound

theorem internMemoryStore_twice (s : StoreRecord) (m n : Memory) :
    internMemoryStore (internMemoryStore s m) n = internMemoryStore s n := by
  simp only [internMemoryStore,List.set_set]

def internCopySource : Wasm.Expr := [.getGlobal 9,.getLocal 1,.binop .i32 (.i .add),
  .load .i32 (some (.i8,.u)) ⟨0,0,0⟩]

/-- The actual scratch-global/local1 address and packed source byte load. -/
theorem intern_copy_source (s : StoreRecord) (f : Frame) (m : Memory) (scratch i : I32) (g : Global)
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g)
    (value : g.val = .int32 scratch) (saved : f.locs[1]? = some (.int32 i))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (room : (scratch+i).toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList internCopySource)
      (s,f,[const32 (extendedByte (memoryView m.data (scratch+i).toNat))]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let load : AdministrativeInstruction := .basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)
  have read : ReduceTuple (s,f,toEList internCopySource)
      (s,f,[const32 scratch,.basic (.getLocal 1),add,load]) := by
    simpa only [ReduceTuple,internCopySource,toEList,List.map_cons,List.map_nil,value,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 9 9 g binding found) [.basic (.getLocal 1),add,load]
  have index : ReduceTuple (s,f,[const32 scratch,.basic (.getLocal 1),add,load])
      (s,f,[const32 scratch,const32 i,add,load]) :=
    reduce_context (Reduce.getLocal saved) [const32 scratch] [add,load] rfl
  have addition : ReduceTuple (s,f,[const32 scratch,const32 i,add,load])
      (s,f,[const32 (scratch+i),load]) := reduce_append (add_step s f scratch i) [load]
  have loaded : ReduceTuple (s,f,[const32 (scratch+i),load])
      (s,f,[const32 (extendedByte (memoryView m.data (scratch+i).toNat))]) :=
    load_byte_step s f m (scratch+i) memoryBinding memoryLookup room
  exact .tail (.tail (.tail (.tail .refl read) index) addition) loaded

/-- One actual name-copy store8 changes exactly the computed destination byte. -/
theorem intern_copy_byte (s : StoreRecord) (f : Frame) (m : Memory) (offset scratch i : Nat) (g : Global)
    (savedOffset : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedI : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i)))
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (targetFits : offset+i < 4294967296) (sourceFits : scratch+i < 4294967296)
    (targetRoom : offset+i+1 ≤ lengthMem m) (sourceRoom : scratch+i+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList InternBody.copyStore)
      (internMemoryStore s (byteMemory m (offset+i) (memoryView m.data (scratch+i))),f,[]) := by
  let target := BitVec.ofNat 32 offset+BitVec.ofNat 32 i
  let src := BitVec.ofNat 32 scratch+BitVec.ofNat 32 i
  let store : AdministrativeInstruction := .basic (.store .i32 (some .i8) ⟨0,0,0⟩)
  have targetNat : target.toNat=offset+i := by
    dsimp only [target]; rw [←BitVec.ofNat_add]; exact Nat.mod_eq_of_lt targetFits
  have sourceNat : src.toNat=scratch+i := by
    dsimp only [src]; rw [←BitVec.ofNat_add]; exact Nat.mod_eq_of_lt sourceFits
  have address := reduceTrans_append (eq_token_address s f 2 1 (BitVec.ofNat 32 offset)
    (BitVec.ofNat 32 i) savedOffset savedI) (toEList internCopySource ++ [store])
  have sourceByte := intern_copy_source s f m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 i) g
    binding found value savedI memoryBinding memoryLookup (by rw [sourceNat]; exact sourceRoom)
  have loadRun := reduceTrans_context sourceByte [const32 target] [store] rfl
  have actual : ReduceTuple
      (s,f,[const32 target,const32 (extendedByte (memoryView m.data src.toNat)),store])
      (internMemoryStore s (byteMemory m (offset+i) (memoryView m.data (scratch+i))),f,[]) := by
    have bounds : 0 < s.mems.length := by
      by_cases h : 0 < s.mems.length
      · exact h
      have none := List.getElem?_eq_none (l := s.mems) (i := 0) (by omega)
      rw [memoryLookup] at none; contradiction
    simpa only [ReduceTuple,targetNat,sourceNat,extended_byte_low,internMemoryStore,updSMem,
      updateListAt_eq_set _ _ _ bounds,store] using
      store_byte_step s f m target (extendedByte (memoryView m.data src.toNat)) memoryBinding memoryLookup
        (by rw [targetNat]; exact targetRoom)
  simpa only [ReduceTrans,ReduceTuple,InternBody.copyStore,internCopySource,toEList,List.map_append,
    List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,target,src,store] using
    (address.trans loadRun).tail actual

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.internMemoryStore_lookup
#print axioms SectorLisp.WasmBridge.internMemoryStore_twice
#print axioms SectorLisp.WasmBridge.intern_copy_source
#print axioms SectorLisp.WasmBridge.intern_copy_byte
