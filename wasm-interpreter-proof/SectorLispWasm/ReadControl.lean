import SectorLispWasm.ReadBody
import SectorLispWasm.InternCorrect

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual scratch-global read and finite load8_u retain the entire store and frame. -/
theorem read_scratch_byte (s : StoreRecord) (f : Frame) (m : Memory) (scratch : I32) (g : Global)
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g) (value : g.val = .int32 scratch)
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (room : scratch.toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList ReadBody.scratchByte)
      (s,f,[const32 (extendedByte (memoryView m.data scratch.toNat))]) := by
  have read : ReduceTuple (s,f,toEList ReadBody.scratchByte)
      (s,f,[const32 scratch,.basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)]) := by
    simpa only [ReduceTuple,ReadBody.scratchByte,toEList,List.map_cons,List.map_nil,const32,value,
      List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 9 9 g binding found) [.basic (.load .i32 (some (.i8,.u)) ⟨0,0,0⟩)]
  exact .tail (.tail .refl read) (load_byte_step s f m scratch memoryBinding memoryLookup room)

/-- Both READ branches execute both comparisons and the real i32.and, including its scratch load. -/
theorem read_token_comparison (s : StoreRecord) (f : Frame) (m : Memory) (length scratch byte : I32) (g : Global)
    (saved : f.locs[0]? = some (.int32 length))
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g) (value : g.val = .int32 scratch)
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (room : scratch.toNat+1 ≤ lengthMem m) :
    ReduceTrans (s,f,toEList (ReadBody.tokenTest byte))
      (s,f,[const32 (wasmBool ((length == 1) && (extendedByte (memoryView m.data scratch.toNat) == byte)))]) := by
  let a := length == 1
  let c := extendedByte (memoryView m.data scratch.toNat) == byte
  let afterLoad : List AdministrativeInstruction := [const32 byte,.basic (.relop .i32 (.i .eq)),.basic (.binop .i32 (.i .and))]
  have first := local_constant_comparison s f 0 length 1 .eq saved
  have cmp : appRelop (.i .eq) (.int32 length) (.int32 1) = a := rfl
  have prefixRun : ReduceTrans (s,f,toEList (ReadBody.tokenTest byte))
      (s,f,[const32 (wasmBool a)] ++ toEList ReadBody.scratchByte ++ afterLoad) := by
    simpa only [ReadBody.tokenTest,ReadBody.lengthTest,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,afterLoad,cmp,const32] using
      reduceTrans_append first (toEList ReadBody.scratchByte ++ afterLoad)
  have loaded : ReduceTrans (s,f,[const32 (wasmBool a)] ++ toEList ReadBody.scratchByte ++ afterLoad)
      (s,f,[const32 (wasmBool a),const32 (extendedByte (memoryView m.data scratch.toNat))] ++ afterLoad) := by
    simpa only [List.cons_append,List.nil_append] using reduceTrans_context
      (read_scratch_byte s f m scratch g binding found value memoryBinding memoryLookup room)
      [const32 (wasmBool a)] afterLoad rfl
  have compared : ReduceTuple
      (s,f,[const32 (wasmBool a),const32 (extendedByte (memoryView m.data scratch.toNat))] ++ afterLoad)
      (s,f,[const32 (wasmBool a),const32 (wasmBool c),.basic (.binop .i32 (.i .and))]) := by
    simpa only [ReduceTuple,afterLoad,const32,c,appRelop,appRelopI,Int.ieq,List.cons_append,List.nil_append] using reduce_context
      (Reduce.simple (ReduceSimple.relop (v1 := .int32 (extendedByte (memoryView m.data scratch.toNat)))
        (v2 := .int32 byte) (t := .i32) (op := .i .eq) rfl rfl rfl))
      [const32 (wasmBool a)] [.basic (.binop .i32 (.i .and))] rfl
  have andBool (a c : Bool) : appBinop (.i .and) (.int32 (wasmBool a)) (.int32 (wasmBool c)) =
      some (.int32 (wasmBool (a && c))) := by cases a <;> cases c <;> rfl
  have finish : ReduceTuple (s,f,[const32 (wasmBool a),const32 (wasmBool c),.basic (.binop .i32 (.i .and))])
      (s,f,[const32 (wasmBool (a && c))]) := .simple (ReduceSimple.binopSuccess rfl rfl rfl (andBool a c))
  exact ((prefixRun.trans loaded).tail compared).tail finish

/-- The original token predicate is true precisely for its single delimiter byte. -/
theorem read_token_singleton {m : Memory} {scratch : Nat} {token : List X86.Byte}
    (stored : TokenStored m scratch token) (nonempty : token ≠ []) (fits : token.length < 4294967296)
    (delimiter : X86.Byte) :
    ((BitVec.ofNat 32 token.length == 1) && (extendedByte (memoryView m.data scratch) == extendedByte delimiter)) =
      decide (token=[delimiter]) := by
  have lengthEq : BitVec.ofNat 32 token.length = 1 ↔ token.length=1 := by
    constructor
    · intro h
      have n := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] using n
    · intro h; rw [h]; rfl
  have lenBool : (BitVec.ofNat 32 token.length == 1) = decide (token.length=1) := by
    simp only [Bool.beq_eq_decide_eq,lengthEq]
  rw [lenBool]
  cases token with
  | nil => contradiction
  | cons head tail =>
    have first : memoryView m.data scratch = head := by
      simpa only [Nat.add_zero] using stored.bytes 0 head (by simp)
    have extEq : extendedByte head = extendedByte delimiter ↔ head=delimiter := by
      constructor
      · intro h
        have n := congrArg BitVec.toNat h
        have a := head.isLt; have b := delimiter.isLt
        simp [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show head.toNat < 4294967296 by omega),
          Nat.mod_eq_of_lt (show delimiter.toNat < 4294967296 by omega)] at n
        exact BitVec.eq_of_toNat_eq n
      · intro h; rw [h]
    simp only [first,Bool.beq_eq_decide_eq,extEq,List.length_cons,List.cons.injEq]
    cases tail with
    | nil => simp
    | cons h t => simp

/-- The actual READ conditional selects its original block after the two real comparisons. -/
theorem read_token_selection (s : StoreRecord) (f : Frame) (m : Memory) (length scratch byte : I32) (g : Global)
    (saved : f.locs[0]? = some (.int32 length))
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g) (value : g.val = .int32 scratch)
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (room : scratch.toNat+1 ≤ lengthMem m) (yes no : Wasm.Expr) :
    ReduceTrans (s,f,toEList (ReadBody.tokenTest byte ++ [.if_ (.result none) yes no]))
      (s,f,[.basic (.block (.result none)
        (if (length == 1) && (extendedByte (memoryView m.data scratch.toNat) == byte) then yes else no))]) := by
  have tested := reduceTrans_append
    (read_token_comparison s f m length scratch byte g saved binding found value memoryBinding memoryLookup room)
    [.basic (.if_ (.result none) yes no)]
  have selected := tested.tail (boolean_if_step s f
    ((length == 1) && (extendedByte (memoryView m.data scratch.toNat) == byte)) yes no)
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append] using selected

/-- A represented nonempty token selects the list branch exactly for its single delimiter. -/
theorem read_token_selection_refines (s : StoreRecord) (f : Frame) (m : Memory) (scratch : Nat)
    (token : List X86.Byte) (delimiter : X86.Byte) (g : Global)
    (saved : f.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length)))
    (binding : f.inst.globs[9]? = some 9) (found : s.globals[9]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (stored : TokenStored m scratch token) (nonempty : token≠[])
    (lengthFits : token.length < 4294967296) (scratchFits : scratch < 4294967296) (yes no : Wasm.Expr) :
    ReduceTrans (s,f,toEList (ReadBody.tokenTest (extendedByte delimiter) ++ [.if_ (.result none) yes no]))
      (s,f,[.basic (.block (.result none) (if token=[delimiter] then yes else no))]) := by
  have nonzero : 0<token.length := List.length_pos_iff.mpr nonempty
  have room : (BitVec.ofNat 32 scratch).toNat+1≤lengthMem m := by
    rw [show (BitVec.ofNat 32 scratch).toNat=scratch from Nat.mod_eq_of_lt scratchFits]
    have capacity:=stored.capacity; omega
  have selected := read_token_selection s f m (BitVec.ofNat 32 token.length) (BitVec.ofNat 32 scratch)
    (extendedByte delimiter) g saved binding found value memoryBinding memoryLookup room yes no
  simpa only [show (BitVec.ofNat 32 scratch).toNat=scratch from Nat.mod_eq_of_lt scratchFits,
    read_token_singleton stored nonempty lengthFits delimiter,decide_eq_true_eq] using selected

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.read_scratch_byte
#print axioms SectorLisp.WasmBridge.read_token_comparison
#print axioms SectorLisp.WasmBridge.read_token_singleton

#print axioms SectorLisp.WasmBridge.read_token_selection
#print axioms SectorLisp.WasmBridge.read_token_selection_refines
