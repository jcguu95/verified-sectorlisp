import SectorLispWasm.ScanControl
import SectorLispWasm.ByteStore

namespace SectorLisp.WasmBridge
open Wasm

def scanAddress : Wasm.Expr := [.getGlobal 9,.getLocal 0,.binop .i32 (.i .add)]
def scanEnd : Wasm.Expr := scanAddress ++ [.const (.int32 1),.binop .i32 (.i .add)]
def scanIncrement : Wasm.Expr := [.getLocal 0,.const (.int32 1),.binop .i32 (.i .add),.setLocal 0]
def scanStore : Wasm.Expr := scanAddress ++ [.getLocal 1,.store .i32 (some .i8) ⟨0,0,0⟩]

theorem scan_append_parts : ScanBody.append = scanEnd ++ [.call 7] ++ scanStore ++ scanIncrement := rfl

/-- Original scratch+length calculation reads the actual bound global and local. -/
theorem scan_address_execution (s : StoreRecord) (f : Frame) (scratch length : I32)
    (address : Nat) (global : Global)
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 scratch) (saved : f.locs[0]? = some (.int32 length)) :
    ReduceTrans (s,f,toEList scanAddress) (s,f,[const32 (scratch+length)]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  have readScratch : ReduceTuple (s,f,toEList scanAddress)
      (s,f,[const32 scratch,.basic (.getLocal 0),add]) := by
    simpa only [ReduceTuple,scanAddress,toEList,List.map_cons,List.map_nil,value,const32,
      List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 9 address global binding found) [.basic (.getLocal 0),add]
  have readLength : ReduceTuple (s,f,[const32 scratch,.basic (.getLocal 0),add])
      (s,f,[const32 scratch,const32 length,add]) :=
    reduce_context (Reduce.getLocal saved) [const32 scratch] [add] rfl
  have sum : ReduceTuple (s,f,[const32 scratch,const32 length,add])
      (s,f,[const32 (scratch+length)]) := add_step s f scratch length
  exact .tail (.tail (.tail .refl readScratch) readLength) sum

/-- Execute the requested end address computation before the real native ensure. -/
theorem scan_end_execution (s : StoreRecord) (f : Frame) (scratch length : I32)
    (address : Nat) (global : Global)
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 scratch) (saved : f.locs[0]? = some (.int32 length)) :
    ReduceTrans (s,f,toEList scanEnd) (s,f,[const32 (scratch+length+1)]) := by
  have start := reduceTrans_append (scan_address_execution s f scratch length address global binding found value saved)
    [const32 1,.basic (.binop .i32 (.i .add))]
  have first : ReduceTrans (s,f,toEList scanEnd)
      (s,f,[const32 (scratch+length),const32 1,.basic (.binop .i32 (.i .add))]) := by
    simpa only [scanEnd,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,const32] using start
  exact first.tail (add_step s f (scratch+length) 1)

/-- The original final assignment changes only the saved token length. -/
theorem scan_increment_execution (s : StoreRecord) (f : Frame) (length : I32)
    (saved : f.locs[0]? = some (.int32 length)) (locals : 0 < f.locs.length) :
    ReduceTrans (s,f,toEList scanIncrement) (s,setLocalFrame f 0 (.int32 (length+1)),[]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setLocal 0)
  have read : ReduceTuple (s,f,toEList scanIncrement) (s,f,[const32 length,const32 1,add,put]) :=
    reduce_append (Reduce.getLocal saved) [const32 1,add,put]
  have increment : ReduceTuple (s,f,[const32 length,const32 1,add,put])
      (s,f,[const32 (length+1),put]) := reduce_append (add_step s f length 1) [put]
  have assign : ReduceTuple (s,f,[const32 (length+1),put]) (s,setLocalFrame f 0 (.int32 (length+1)),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail .refl read) increment) assign

/-- Actual scratch address and old-pending reads precede the one-byte physical store. -/
theorem scan_store_execution (s : StoreRecord) (f : Frame) (m : Memory) (scratch length old : I32)
    (address : Nat) (global : Global)
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 scratch) (saved : f.locs[0]? = some (.int32 length))
    (savedOld : f.locs[1]? = some (.int32 old))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (room : (scratch+length).toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList scanStore)
      (updSMem s (updateListAt s.mems 0 (byteMemory m (scratch+length).toNat (BitVec.ofNat 8 old.toNat))),f,[]) := by
  let put : AdministrativeInstruction := .basic (.store .i32 (some .i8) ⟨0,0,0⟩)
  have start := reduceTrans_append (scan_address_execution s f scratch length address global binding found value saved)
    [.basic (.getLocal 1),put]
  have readOld : ReduceTuple (s,f,[const32 (scratch+length),.basic (.getLocal 1),put])
      (s,f,[const32 (scratch+length),const32 old,put]) :=
    reduce_context (Reduce.getLocal savedOld) [const32 (scratch+length)] [put] rfl
  have write : ReduceTuple (s,f,[const32 (scratch+length),const32 old,put])
      (updSMem s (updateListAt s.mems 0 (byteMemory m (scratch+length).toNat (BitVec.ofNat 8 old.toNat))),f,[]) :=
    store_byte_step s f m (scratch+length) old memoryBinding memoryLookup room
  simpa only [ReduceTrans,ReduceTuple,scanStore,toEList,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,put] using (start.tail readOld).tail write

/-- The stated rounding bound prevents both scratch-address and end-address wraparound. -/
theorem scan_append_address_bounds (scratch length : I32)
    (nowrap : scratch.toNat+length.toNat+1+65535 < 4294967296) :
    (scratch+length).toNat = scratch.toNat+length.toNat ∧
    (scratch+length+1).toNat = scratch.toNat+length.toNat+1 ∧
    (scratch+length+1).toNat+65535 < 4294967296 := by
  have sum : (scratch+length).toNat = scratch.toNat+length.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have finish : (scratch+length+1).toNat = scratch.toNat+length.toNat+1 := by
    rw [BitVec.toNat_add,sum]; change (scratch.toNat+length.toNat+1)%4294967296 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨sum,finish,by rw [finish]; exact nowrap⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_append_parts
#print axioms SectorLisp.WasmBridge.scan_address_execution
#print axioms SectorLisp.WasmBridge.scan_end_execution
#print axioms SectorLisp.WasmBridge.scan_increment_execution
#print axioms SectorLisp.WasmBridge.scan_store_execution
#print axioms SectorLisp.WasmBridge.scan_append_address_bounds
