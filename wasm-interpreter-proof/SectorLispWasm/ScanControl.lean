import SectorLispWasm.ScanBody
import SectorLispWasm.ReadKeyRefinement

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual local/constant relation, uniformly for every word and integer comparison. -/
theorem local_constant_comparison (s : StoreRecord) (f : Frame) (j : Nat) (word limit : I32)
    (op : RelopI) (saved : f.locs[j]? = some (.int32 word)) :
    ReduceTrans (s,f,toEList [.getLocal j,.const (.int32 limit),.relop .i32 (.i op)])
      (s,f,[const32 (wasmBool (appRelop (.i op) (.int32 word) (.int32 limit)))]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i op))
  have read : ReduceTuple (s,f,toEList [.getLocal j,.const (.int32 limit),.relop .i32 (.i op)])
      (s,f,[const32 word,const32 limit,cmp]) :=
    reduce_append (Reduce.getLocal saved) [const32 limit,cmp]
  have compare : ReduceTuple (s,f,[const32 word,const32 limit,cmp])
      (s,f,[const32 (wasmBool (appRelop (.i op) (.int32 word) (.int32 limit)))]) :=
    .simple (ReduceSimple.relop (v1 := .int32 word) (v2 := .int32 limit) (t := .i32) (op := .i op) rfl rfl rfl)
  exact .tail (.tail .refl read) compare

/-- A real i32 boolean if selects its original block. -/
theorem boolean_if_step (s : StoreRecord) (f : Frame) (condition : Bool) (yes no : Wasm.Expr) :
    ReduceTuple (s,f,[const32 (wasmBool condition),.basic (.if_ (.result none) yes no)])
      (s,f,[.basic (.block (.result none) (if condition then yes else no))]) := by
  cases condition
  · simpa only [ReduceTuple,wasmBool,Bool.false_eq_true,ite_false,const32,Int.zero,BitVec.ofNat_eq_ofNat] using
      (Reduce.simple (ReduceSimple.ifFalse (n := (0 : I32)) (tf := .result none) (e1s := yes) (e2s := no) rfl))
  · simpa only [ReduceTuple,wasmBool,ite_true,const32,Int.one,BitVec.ofNat_eq_ofNat] using
      (Reduce.simple (ReduceSimple.ifTrue (n := (1 : I32)) (tf := .result none) (e1s := yes) (e2s := no) (by decide)))

def scanContinue (old key : I32) : Bool := decide (41 < key.toNat) && decide (41 < old.toNat)

/-- The original second scan condition uses two actual comparisons and i32.and. -/
theorem scan_continue_comparison (s : StoreRecord) (f : Frame) (old key : I32)
    (savedOld : f.locs[1]? = some (.int32 old)) (savedKey : f.locs[2]? = some (.int32 key)) :
    ReduceTrans (s,f,toEList (ScanBody.continueCheck.take 7))
      (s,f,[const32 (wasmBool (scanContinue old key))]) := by
  let first : Wasm.Expr := [.getLocal 2,.const (.int32 41),.relop .i32 (.i (.gt .u))]
  let second : Wasm.Expr := [.getLocal 1,.const (.int32 41),.relop .i32 (.i (.gt .u))]
  let join : AdministrativeInstruction := .basic (.binop .i32 (.i .and))
  have h1 := local_constant_comparison s f 2 key 41 (.gt .u) savedKey
  have h2 := local_constant_comparison s f 1 old 41 (.gt .u) savedOld
  have cmpKey : appRelop (.i (.gt .u)) (.int32 key) (.int32 41) = decide (41 < key.toNat) := rfl
  have cmpOld : appRelop (.i (.gt .u)) (.int32 old) (.int32 41) = decide (41 < old.toNat) := rfl
  have start : ReduceTrans (s,f,toEList first ++ toEList second ++ [join])
      (s,f,[const32 (wasmBool (decide (41 < key.toNat)))] ++ toEList second ++ [join]) := by
    simpa only [List.append_assoc,cmpKey] using reduceTrans_append h1 (toEList second ++ [join])
  have next : ReduceTrans
      (s,f,[const32 (wasmBool (decide (41 < key.toNat)))] ++ toEList second ++ [join])
      (s,f,[const32 (wasmBool (decide (41 < key.toNat))),const32 (wasmBool (decide (41 < old.toNat))),join]) := by
    simpa only [cmpOld,List.cons_append,List.nil_append] using
      reduceTrans_context h2 [const32 (wasmBool (decide (41 < key.toNat)))] [join] rfl
  have andBool (a b : Bool) :
      appBinop (.i .and) (.int32 (wasmBool a)) (.int32 (wasmBool b)) = some (.int32 (wasmBool (a && b))) := by
    cases a <;> cases b <;> rfl
  have finish : ReduceTuple
      (s,f,[const32 (wasmBool (decide (41 < key.toNat))),const32 (wasmBool (decide (41 < old.toNat))),join])
      (s,f,[const32 (wasmBool (scanContinue old key))]) :=
    .simple (ReduceSimple.binopSuccess rfl rfl rfl (andBool _ _))
  simpa only [ReduceTrans,ReduceTuple,ScanBody.continueCheck,List.take,toEList,List.map_cons,List.map_nil,
    first,second,join,List.cons_append,List.nil_append] using (start.trans next).tail finish

/-- Actual whitespace if selection, stopping before the recursive callee body. -/
theorem scan_space_selection (s : StoreRecord) (f : Frame) (old : I32)
    (saved : f.locs[1]? = some (.int32 old)) :
    ReduceTrans (s,f,toEList ScanBody.spaceCheck)
      (s,f,[.basic (.block (.result none) (if old.toNat ≤ 32 then ScanBody.repeatBranch 25 else []))]) := by
  have compare := local_constant_comparison s f 1 old 32 (.le .u) saved
  have cmp : appRelop (.i (.le .u)) (.int32 old) (.int32 32) = decide (old.toNat ≤ 32) := by
    by_cases le : old.toNat ≤ 32
    · simp [appRelop,appRelopI,Int.ileU,BitVec.ult,le,show ¬32 < old.toNat by omega]
    · simp [appRelop,appRelopI,Int.ileU,BitVec.ult,le,show 32 < old.toNat by omega]
  have first := reduceTrans_append compare [.basic (.if_ (.result none) (ScanBody.repeatBranch 25) [])]
  have first' : ReduceTrans (s,f,toEList ScanBody.spaceCheck)
      (s,f,[const32 (wasmBool (decide (old.toNat ≤ 32))),.basic (.if_ (.result none) (ScanBody.repeatBranch 25) [])]) := by
    simpa only [ScanBody.spaceCheck,toEList,List.map_cons,List.map_nil,cmp,List.cons_append,List.nil_append] using first
  simpa only [ReduceTrans,ReduceTuple,decide_eq_true_eq] using first'.tail (boolean_if_step s f (decide (old.toNat ≤ 32)) (ScanBody.repeatBranch 25) [])

/-- Actual long-token if selection follows the real i32.and result. -/
theorem scan_continue_selection (s : StoreRecord) (f : Frame) (old key : I32)
    (savedOld : f.locs[1]? = some (.int32 old)) (savedKey : f.locs[2]? = some (.int32 key)) :
    ReduceTrans (s,f,toEList ScanBody.continueCheck)
      (s,f,[.basic (.block (.result none) (if scanContinue old key then ScanBody.repeatBranch 26 else []))]) := by
  have compare := scan_continue_comparison s f old key savedOld savedKey
  have first := reduceTrans_append compare [.basic (.if_ (.result none) (ScanBody.repeatBranch 26) [])]
  have first' : ReduceTrans (s,f,toEList ScanBody.continueCheck)
      (s,f,[const32 (wasmBool (scanContinue old key)),.basic (.if_ (.result none) (ScanBody.repeatBranch 26) [])]) := by
    simpa only [ScanBody.continueCheck,List.take,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using first
  exact first'.tail (boolean_if_step s f (scanContinue old key) (ScanBody.repeatBranch 26) [])

/-- The two actual continuation conditions coincide with the original byte scanner decision. -/
theorem scan_source_continuation (old key : X86.Byte) :
    ((extendedByte old).toNat ≤ 32 ∨ scanContinue (extendedByte old) (extendedByte key) = true) ↔
      X86.tokenDecisionTarget old key = 88 := by
  have oldNat : (extendedByte old).toNat = old.toNat := by
    have h := old.isLt; simp [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show old.toNat < 4294967296 by omega)]
  have keyNat : (extendedByte key).toNat = key.toNat := by
    have h := key.isLt; simp [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show key.toNat < 4294967296 by omega)]
  simp only [scanContinue,oldNat,keyNat,Bool.and_eq_true,decide_eq_true_eq]
  unfold X86.tokenDecisionTarget
  by_cases space : old.toNat ≤ 32
  · simp [space]
  · by_cases paren : old.toNat ≤ 41
    · have no : ¬41 < old.toNat := by omega
      simp [space,paren,no]
    · have yes : 41 < old.toNat := by omega
      by_cases more : 41 < key.toNat <;> simp [space,paren,yes,more]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.local_constant_comparison
#print axioms SectorLisp.WasmBridge.boolean_if_step
#print axioms SectorLisp.WasmBridge.scan_continue_comparison
#print axioms SectorLisp.WasmBridge.scan_space_selection
#print axioms SectorLisp.WasmBridge.scan_continue_selection
#print axioms SectorLisp.WasmBridge.scan_source_continuation
