import SectorLispWasm.EqTokenBody
import SectorLispWasm.ByteMemory
import SectorLispWasm.MoveCursor
import SectorLispWasm.ScanControl

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual two-local addition, retaining the original store and frame. -/
theorem eq_token_address (s : StoreRecord) (f : Frame) (j k : Nat) (a b : I32)
    (lhs : f.locs[j]? = some (.int32 a)) (rhs : f.locs[k]? = some (.int32 b)) :
    ReduceTrans (s,f,toEList [.getLocal j,.getLocal k,.binop .i32 (.i .add)])
      (s,f,[const32 (a+b)]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  have h1 : ReduceTuple (s,f,toEList [.getLocal j,.getLocal k,.binop .i32 (.i .add)])
      (s,f,[const32 a,.basic (.getLocal k),add]) :=
    reduce_append (Reduce.getLocal lhs) [.basic (.getLocal k),add]
  have h2 : ReduceTuple (s,f,[const32 a,.basic (.getLocal k),add])
      (s,f,[const32 a,const32 b,add]) :=
    reduce_context (Reduce.getLocal rhs) [const32 a] [add] rfl
  have path : ReduceTrans (s,f,toEList [.getLocal j,.getLocal k,.binop .i32 (.i .add)])
      (s,f,[const32 a,const32 b,add]) := .tail (.tail .refl h1) h2
  exact path.tail (add_step s f a b)

/-- Each name byte is loaded from the real finite linear memory. -/
theorem eq_token_name_byte (s : StoreRecord) (f : Frame) (m : Memory) (offset i : I32)
    (savedOffset : f.locs[0]? = some (.int32 offset)) (savedI : f.locs[2]? = some (.int32 i))
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (room : (offset+i).toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList EqTokenBody.nameByte)
      (s,f,[const32 (extendedByte (memoryView m.data (offset+i).toNat))]) := by
  have address := reduceTrans_append (eq_token_address s f 0 2 offset i savedOffset savedI)
    [.basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)]
  simpa only [ReduceTrans,ReduceTuple,EqTokenBody.nameByte,toEList,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append] using address.tail (show ReduceTuple (s,f,[const32 (offset+i)] ++ [.basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)])
      (s,f,[const32 (extendedByte (memoryView m.data (offset+i).toNat))]) from
      load_byte_step s f m (offset+i) binding found room)

/-- The token byte uses global9 and the actual comparison cursor. -/
theorem eq_token_token_byte (s : StoreRecord) (f : Frame) (m : Memory) (scratch i : I32)
    (address : Nat) (global : Global)
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 scratch) (saved : f.locs[2]? = some (.int32 i))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (room : (scratch+i).toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList EqTokenBody.tokenByte)
      (s,f,[const32 (extendedByte (memoryView m.data (scratch+i).toNat))]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let load : AdministrativeInstruction := .basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)
  have h1 : ReduceTuple (s,f,toEList EqTokenBody.tokenByte)
      (s,f,[const32 scratch,.basic (.getLocal 2),add,load]) := by
    simpa only [ReduceTuple,EqTokenBody.tokenByte,toEList,List.map_cons,List.map_nil,value,const32,
      List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 9 address global binding found) [.basic (.getLocal 2),add,load]
  have h2 : ReduceTuple (s,f,[const32 scratch,.basic (.getLocal 2),add,load])
      (s,f,[const32 scratch,const32 i,add,load]) :=
    reduce_context (Reduce.getLocal saved) [const32 scratch] [add,load] rfl
  have h3 : ReduceTuple (s,f,[const32 scratch,const32 i,add,load])
      (s,f,[const32 (scratch+i),load]) := reduce_append (add_step s f scratch i) [load]
  have path : ReduceTrans (s,f,toEList EqTokenBody.tokenByte) (s,f,[const32 (scratch+i),load]) :=
    .tail (.tail (.tail .refl h1) h2) h3
  exact path.tail
    (load_byte_step s f m (scratch+i) memoryBinding memoryFound room)

/-- Byte comparison selects the shipped branch, without assuming a load or comparison result. -/
theorem eq_token_different (s : StoreRecord) (f : Frame) (m : Memory) (offset scratch i : I32)
    (address : Nat) (global : Global)
    (savedOffset : f.locs[0]? = some (.int32 offset)) (savedI : f.locs[2]? = some (.int32 i))
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 scratch)
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (nameRoom : (offset+i).toNat+1 ≤ lengthMem m) (tokenRoom : (scratch+i).toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList EqTokenBody.different)
      (s,f,[.basic (.block (.result none)
        (if memoryView m.data (offset+i).toNat = memoryView m.data (scratch+i).toNat then [] else EqTokenBody.no))]) := by
  let a := memoryView m.data (offset+i).toNat
  let b := memoryView m.data (scratch+i).toNat
  let suffix : List AdministrativeInstruction := [.basic (.relop .i32 (.i .ne)),.basic (.if_ (.result none) EqTokenBody.no [])]
  have h1 := reduceTrans_append (eq_token_name_byte s f m offset i savedOffset savedI memoryBinding memoryFound nameRoom)
    (toEList EqTokenBody.tokenByte ++ suffix)
  have h2 := reduceTrans_context (eq_token_token_byte s f m scratch i address global binding found value savedI
    memoryBinding memoryFound tokenRoom) [const32 (extendedByte a)] suffix rfl
  have h3 : ReduceTuple (s,f,[const32 (extendedByte a),const32 (extendedByte b)] ++ suffix)
      (s,f,[const32 (wasmBool (decide (a ≠ b))),.basic (.if_ (.result none) EqTokenBody.no [])]) := by
    have injective : extendedByte a = extendedByte b ↔ a=b := by
      constructor
      · intro h
        have h' := congrArg BitVec.toNat h
        have ha := a.isLt; have hb := b.isLt
        simp [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.toNat < 4294967296 by omega),
          Nat.mod_eq_of_lt (show b.toNat < 4294967296 by omega)] at h'
        exact BitVec.eq_of_toNat_eq h'
      · intro h; rw [h]
    have cmp : appRelop (.i .ne) (.int32 (extendedByte a)) (.int32 (extendedByte b)) = decide (a ≠ b) := by
      simp only [appRelop,appRelopI,Int.ine,Int.ieq,Bool.beq_eq_decide_eq,injective]
      by_cases same : a=b <;> simp [same]
    simpa only [ReduceTuple,const32,suffix,cmp,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 (extendedByte a))
        (v2 := .int32 (extendedByte b)) (t := .i32) (op := .i .ne) rfl rfl rfl))
        [.basic (.if_ (.result none) EqTokenBody.no [])]
  have start : ReduceTrans (s,f,toEList EqTokenBody.different)
      (s,f,[const32 (wasmBool (decide (a ≠ b))),.basic (.if_ (.result none) EqTokenBody.no [])]) := by
    simpa only [ReduceTrans,ReduceTuple,EqTokenBody.different,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,suffix,a,b] using (h1.trans h2).tail h3
  have choose := start.tail (boolean_if_step s f (decide (a ≠ b)) EqTokenBody.no [])
  change ReduceTrans (s,f,toEList EqTokenBody.different)
    (s,f,[.basic (.block (.result none) (if a=b then [] else EqTokenBody.no))])
  by_cases same : a=b
  · simpa only [ReduceTrans,ReduceTuple,same,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false,ite_true] using choose
  · have different : decide (a ≠ b) = true := decide_eq_true same
    simpa only [ReduceTrans,ReduceTuple,same,different,ite_false,ite_true] using choose

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.eq_token_address
#print axioms SectorLisp.WasmBridge.eq_token_name_byte
#print axioms SectorLisp.WasmBridge.eq_token_token_byte
#print axioms SectorLisp.WasmBridge.eq_token_different
