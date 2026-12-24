import SectorLispWasm.ScanAppendArithmetic

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete bindings and finite memory/resources for the original scratch append.
All fields are state/representation facts; none assumes a callee execution. -/
structure ScanAppendContext (s : StoreRecord) (f : Frame) (m : Memory) (scratch length : I32) where
  scratchAddress : Nat
  scratchGlobal : Global
  ensureAddress : Nat
  requireAddress : Nat
  pages : Nat
  scratchBinding : f.inst.globs[9]? = some scratchAddress
  scratchLookup : s.globals[scratchAddress]? = some scratchGlobal
  scratchValue : scratchGlobal.val = .int32 scratch
  memoryBinding : f.inst.memory[0]? = some 0
  memoryLookup : s.mems[0]? = some m
  ensureBinding : f.inst.funcs[7]? = some ensureAddress
  ensureClosure : s.funcs[ensureAddress]? = some
    (.funcNative f.inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body)
  requireBinding : f.inst.funcs[5]? = some requireAddress
  requireClosure : s.funcs[requireAddress]? = some
    (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  wholePages : lengthMem m = pages*pageSize
  memoryType : m.type.address = .i32
  pagesFit : pages < 65536
  nowrap : scratch.toNat+length.toNat+1+65535 < 4294967296
  capacity : max pages (ceilingPages (scratch+length+1).toNat) ≤ m.type.address.pageLimit
  maximum : m.type.limits.max.all (max pages (ceilingPages (scratch+length+1).toNat) ≤ ·) = true

def scratchAppendMemory (m : Memory) (scratch length old : I32) : Memory :=
  byteMemory (ensuredMemory m (scratch+length+1)) (scratch+length).toNat (BitVec.ofNat 8 old.toNat)
def scratchAppendStore (s : StoreRecord) (m : Memory) (scratch length old : I32) : StoreRecord :=
  updSMem (ensureStore s m (scratch+length+1))
    (updateListAt (ensureStore s m (scratch+length+1)).mems 0 (scratchAppendMemory m scratch length old))

/-- Full actual append: native ensure7, physical store8, length increment and retained frame. -/
theorem scan_append_execution (s : StoreRecord) (f : Frame) (m : Memory) (scratch length old : I32)
    (h : ScanAppendContext s f m scratch length)
    (savedLength : f.locs[0]? = some (.int32 length)) (savedOld : f.locs[1]? = some (.int32 old))
    (locals : 0 < f.locs.length) :
    ReduceTrans (s,f,toEList ScanBody.append)
      (scratchAppendStore s m scratch length old,setLocalFrame f 0 (.int32 (length+1)),[]) := by
  let s1 := ensureStore s m (scratch+length+1)
  let m1 := ensuredMemory m (scratch+length+1)
  have bounds := scan_append_address_bounds scratch length h.nowrap
  have endArgs := reduceTrans_append
    (scan_end_execution s f scratch length h.scratchAddress h.scratchGlobal
      h.scratchBinding h.scratchLookup h.scratchValue savedLength) [.basic (.call 7)]
  have ensureRun := ensure_call_execution s f f.inst m (scratch+length+1) h.pages h.ensureAddress h.requireAddress
    h.ensureBinding h.ensureClosure h.memoryBinding h.memoryLookup h.wholePages h.memoryType h.pagesFit
    bounds.2.2 h.capacity h.maximum h.requireBinding h.requireClosure
  have ensured : ReduceTrans (s,f,toEList (scanEnd ++ [.call 7])) (s1,f,[]) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,s1] using endArgs.trans ensureRun
  have lookup1 : s1.globals[h.scratchAddress]? = some h.scratchGlobal := by
    rw [show s1.globals=s.globals from (ensureStore_fields s m (scratch+length+1)).2.2]
    exact h.scratchLookup
  have memory1 : s1.mems[0]? = some m1 := ensureStore_lookup s m (scratch+length+1) h.memoryLookup
  have room : (scratch+length).toNat+1 ≤ lengthMem m1 := by
    have covers := ensuredMemory_covers m (scratch+length+1) h.pages h.wholePages
    rw [bounds.2.1] at covers; rw [bounds.1]; exact covers
  have write := scan_store_execution s1 f m1 scratch length old h.scratchAddress h.scratchGlobal
    h.scratchBinding lookup1 h.scratchValue savedLength savedOld h.memoryBinding memory1 room
  have increment := scan_increment_execution (scratchAppendStore s m scratch length old) f length savedLength locals
  have stored : ReduceTrans (s1,f,toEList (scanStore ++ scanIncrement))
      (scratchAppendStore s m scratch length old,setLocalFrame f 0 (.int32 (length+1)),[]) := by
    have begin := reduceTrans_append write (toEList scanIncrement)
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,scratchAppendStore,
      scratchAppendMemory,s1,m1] using begin.trans increment
  rw [scan_append_parts]
  have start := reduceTrans_append ensured (toEList (scanStore ++ scanIncrement))
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc] using start.trans stored

/-- The real pending>space condition selects the original append block. -/
theorem scan_append_selection (s : StoreRecord) (f : Frame) (old : I32)
    (saved : f.locs[1]? = some (.int32 old)) :
    ReduceTrans (s,f,toEList ScanBody.appendCheck)
      (s,f,[.basic (.block (.result none) (if 32 < old.toNat then ScanBody.append else []))]) := by
  have compare := local_constant_comparison s f 1 old 32 (.gt .u) saved
  have cmp : appRelop (.i (.gt .u)) (.int32 old) (.int32 32) = decide (32 < old.toNat) := rfl
  have begin := reduceTrans_append compare [.basic (.if_ (.result none) ScanBody.append [])]
  have first : ReduceTrans (s,f,toEList ScanBody.appendCheck)
      (s,f,[const32 (wasmBool (decide (32 < old.toNat))),.basic (.if_ (.result none) ScanBody.append [])]) := by
    simpa only [ScanBody.appendCheck,toEList,List.map_cons,List.map_nil,cmp,List.cons_append,List.nil_append] using begin
  simpa only [ReduceTrans,ReduceTuple,decide_eq_true_eq] using
    first.tail (boolean_if_step s f (decide (32 < old.toNat)) ScanBody.append [])

/-- Whitespace pending performs no append, memory growth or length update. -/
theorem scan_append_space (s : StoreRecord) (f : Frame) (old : I32)
    (saved : f.locs[1]? = some (.int32 old)) (space : old.toNat ≤ 32) :
    ReduceTrans (s,f,toEList ScanBody.appendCheck) (s,f,[]) := by
  have selected : ReduceTrans (s,f,toEList ScanBody.appendCheck)
      (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [show ¬32 < old.toNat by omega,ite_false] using scan_append_selection s f old saved
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- Nonspace pending executes the entire actual append block and its normal block exit. -/
theorem scan_append_nonspace (s : StoreRecord) (f : Frame) (m : Memory) (scratch length old : I32)
    (h : ScanAppendContext s f m scratch length)
    (savedLength : f.locs[0]? = some (.int32 length)) (savedOld : f.locs[1]? = some (.int32 old))
    (locals : 0 < f.locs.length) (nonspace : 32 < old.toNat) :
    ReduceTrans (s,f,toEList ScanBody.appendCheck)
      (scratchAppendStore s m scratch length old,setLocalFrame f 0 (.int32 (length+1)),[]) := by
  have selected : ReduceTrans (s,f,toEList ScanBody.appendCheck)
      (s,f,[.basic (.block (.result none) ScanBody.append)]) := by
    simpa only [nonspace,ite_true] using scan_append_selection s f old savedOld
  exact selected.trans (void_block_execution
    (scan_append_execution s f m scratch length old h savedLength savedOld locals))

/-- Exact new memory and preservation of every global/function/table by scratch append. -/
theorem scratchAppendStore_observations (s : StoreRecord) (f : Frame) (m : Memory)
    (scratch length old : I32) (h : ScanAppendContext s f m scratch length) :
    (scratchAppendStore s m scratch length old).mems[0]? = some (scratchAppendMemory m scratch length old) ∧
    (scratchAppendStore s m scratch length old).globals = s.globals ∧
    (scratchAppendStore s m scratch length old).funcs = s.funcs ∧
    (scratchAppendStore s m scratch length old).tables = s.tables := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [scratchAppendStore,updSMem,updateListAt]
  · exact (ensureStore_fields s m (scratch+length+1)).2.2
  · exact (ensureStore_fields s m (scratch+length+1)).1
  · exact (ensureStore_fields s m (scratch+length+1)).2.1

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_append_execution
#print axioms SectorLisp.WasmBridge.scan_append_selection
#print axioms SectorLisp.WasmBridge.scan_append_space
#print axioms SectorLisp.WasmBridge.scan_append_nonspace
#print axioms SectorLisp.WasmBridge.scratchAppendStore_observations
