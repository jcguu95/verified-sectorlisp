import SectorLispWasm.Execution
import SectorLispWasm.CollectBody

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def moveWordCode (off : Nat) : List AdministrativeInstruction :=
  [.basic (.getLocal 7),.basic (.getLocal 6),.basic (.load .i32 none ⟨0,2,off⟩),
    .basic (.store .i32 none ⟨0,2,off⟩)]

/-- Original local-read/load/store sequence; the loaded word is derived from finite memory. -/
theorem move_word_execution (s : StoreRecord) (f : Frame) (m : Memory) (source target : I32) (off : Nat)
    (fromLocal : f.locs[6]? = some (.int32 source)) (toLocal : f.locs[7]? = some (.int32 target))
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (readBound : source.toNat+off+4 ≤ lengthMem m) (writeBound : target.toNat+off+4 ≤ lengthMem m) :
    ReduceTrans (s,f,moveWordCode off)
      (updSMem s (updateListAt s.mems 0 (wordMemory m (target.toNat+off)
        (load32 (memoryView m.data) (source.toNat+off)))),f,[]) := by
  let loadI : AdministrativeInstruction := .basic (.load .i32 none ⟨0,2,off⟩)
  let storeI : AdministrativeInstruction := .basic (.store .i32 none ⟨0,2,off⟩)
  let word := load32 (memoryView m.data) (source.toNat+off)
  have h1 : ReduceTuple (s,f,moveWordCode off)
      (s,f,[const32 target,.basic (.getLocal 6),loadI,storeI]) := by
    simpa only [ReduceTuple,moveWordCode,loadI,storeI,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal toLocal) [.basic (.getLocal 6),loadI,storeI]
  have h2 : ReduceTuple (s,f,[const32 target,.basic (.getLocal 6),loadI,storeI])
      (s,f,[const32 target,const32 source,loadI,storeI]) := by
    simpa only [ReduceTuple,loadI,storeI,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal fromLocal) [const32 target] [loadI,storeI] rfl
  have h3 : ReduceTuple (s,f,[const32 target,const32 source,loadI,storeI])
      (s,f,[const32 target,const32 word,storeI]) := by
    simpa only [ReduceTuple,loadI,storeI,word,const32,List.cons_append,List.nil_append] using
      reduce_context (load_word_step_offset s f m source off binding memory readBound)
        [const32 target] [storeI] rfl
  have h4 : ReduceTuple (s,f,[const32 target,const32 word,storeI])
      (updSMem s (updateListAt s.mems 0 (wordMemory m (target.toNat+off) word)),f,[]) :=
    store_word_step_offset s f m target word off binding memory writeBound
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

/-- Actual snapshot transfer of two words, without applying pointer renumbering again. -/
def movedCellMemory (m : Memory) (source target : Nat) : Memory :=
  wordMemory (wordMemory m (cellAddress target) (load32 (memoryView m.data) (cellAddress source)))
    (cellAddress target+4) (load32 (memoryView m.data) (cellAddress source+4))

/-- A forward car store cannot change the cdr still to be loaded, even at zero distance. -/
theorem moved_car_preserves_source_cdr (m : Memory) (source target : Nat)
    (order : target ≤ source) (capacity : cellAddress target+4 ≤ lengthMem m) :
    load32 (memoryView (wordMemory m (cellAddress target)
      (load32 (memoryView m.data) (cellAddress source))).data) (cellAddress source+4) =
      load32 (memoryView m.data) (cellAddress source+4) := by
  apply wordMemory_preserves_other _ _ _ _ capacity
  right
  unfold cellAddress
  omega

/-- Both real load/store pairs execute in original car-before-cdr order. -/
theorem move_cell_execution (s : StoreRecord) (f : Frame) (m : Memory) (source target : Nat)
    (fromLocal : f.locs[6]? = some (.int32 (BitVec.ofNat 32 (cellAddress source))))
    (toLocal : f.locs[7]? = some (.int32 (BitVec.ofNat 32 (cellAddress target))))
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (order : target ≤ source) (sourceFits : cellAddress source < 4294967296)
    (readBound : cellAddress source+8 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList CollectBody.cellCode)
      (updSMem s (updateListAt s.mems 0 (movedCellMemory m source target)),f,[]) := by
  have targetFits : cellAddress target < 4294967296 := by unfold cellAddress at sourceFits ⊢; omega
  have writeBound : cellAddress target+8 ≤ lengthMem m := by unfold cellAddress at readBound ⊢; omega
  have fromNat : (BitVec.ofNat 32 (cellAddress source)).toNat = cellAddress source := Nat.mod_eq_of_lt sourceFits
  have toNat : (BitVec.ofNat 32 (cellAddress target)).toNat = cellAddress target := Nat.mod_eq_of_lt targetFits
  let m1 := wordMemory m (cellAddress target) (load32 (memoryView m.data) (cellAddress source))
  let s1 := updSMem s (updateListAt s.mems 0 m1)
  have first : ReduceTrans (s,f,moveWordCode 0) (s1,f,[]) := by
    simpa only [fromNat,toNat,Nat.add_zero,m1,s1] using
      move_word_execution s f m (BitVec.ofNat 32 (cellAddress source))
        (BitVec.ofNat 32 (cellAddress target)) 0 fromLocal toLocal binding memory
        (by rw [fromNat]; omega) (by rw [toNat]; omega)
  have memory1 : s1.mems[0]? = some m1 := by simp [s1,updSMem,updateListAt]
  have length1 : lengthMem m1 = lengthMem m := wordMemory_length _ _ _ (by omega)
  have cdr := moved_car_preserves_source_cdr m source target order (by omega)
  have second : ReduceTrans (s1,f,moveWordCode 4)
      (updSMem s (updateListAt s.mems 0 (movedCellMemory m source target)),f,[]) := by
    have run := move_word_execution s1 f m1 (BitVec.ofNat 32 (cellAddress source))
      (BitVec.ofNat 32 (cellAddress target)) 4 fromLocal toLocal binding memory1
      (by rw [fromNat,length1]; omega) (by rw [toNat,length1]; omega)
    simpa [fromNat,toNat,m1,s1,movedCellMemory,cdr,updSMem,updateListAt] using run
  have shape : toEList CollectBody.cellCode = moveWordCode 0 ++ moveWordCode 4 := rfl
  have firstRest := reduceTrans_append first (moveWordCode 4)
  rw [shape]
  have firstRest' : ReduceTrans (s,f,moveWordCode 0 ++ moveWordCode 4)
      (s1,f,moveWordCode 4) := by simpa only [List.nil_append] using firstRest
  exact firstRest'.trans second

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.move_word_execution
#print axioms SectorLisp.WasmBridge.moved_car_preserves_source_cdr
#print axioms SectorLisp.WasmBridge.move_cell_execution
