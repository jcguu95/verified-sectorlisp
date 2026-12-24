import SectorLispWasm.PrintBody
import SectorLispWasm.ByteMemory

namespace SectorLisp.WasmBridge
open Wasm

/-- The original unsigned offset test and successful native require; no guard execution premise. -/
theorem name_guard_execution (s : StoreRecord) (f : Frame) (offset : I32) (address : Nat)
    (saved : f.locs[0]? = some (.int32 offset)) (atom : offset.toNat < 32768)
    (binding : f.inst.funcs[5]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList PrintBody.nameGuard) (s,f,[]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let rest := [const32 17,const32 0,.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList PrintBody.nameGuard)
      (s,f,[const32 offset,const32 32768,cmp] ++ rest) := by
    exact reduce_append (Reduce.getLocal saved) ([const32 32768,cmp] ++ rest)
  have comparison : appRelop (.i (.lt .u)) (.int32 offset) (.int32 32768) = true := by
    change decide (offset.toNat < 32768) = true
    simp only [atom,decide_true]
  have compare : ReduceTuple (s,f,[const32 offset,const32 32768,cmp] ++ rest)
      (s,f,[const32 1] ++ rest) := by
    have step : Reduce s f [const32 offset,const32 32768,cmp]
        s f [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 offset) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 offset) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step rest
  have start : ReduceTrans (s,f,toEList PrintBody.nameGuard)
      (s,f,[const32 1,const32 17,const32 0,.basic (.call 5)]) := .tail (.tail .refl read) compare
  exact start.trans (require_call_execution s f f.inst address 1 17 0 binding closure (by decide))

/-- Actual local read/eqz/if selects the original void branch. -/
theorem local_zero_if (s : StoreRecord) (f : Frame) (j : Nat) (x : I32) (yes no : Wasm.Expr)
    (saved : f.locs[j]? = some (.int32 x)) :
    ReduceTrans (s,f,toEList [.getLocal j,.testop .i32 .eqz,.if_ (.result none) yes no])
      (s,f,[.basic (.block (.result none) (if x=BitVec.ofNat 32 0 then yes else no))]) := by
  let test : AdministrativeInstruction := .basic (.testop .i32 .eqz)
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) yes no)
  have read : ReduceTuple (s,f,toEList [.getLocal j,.testop .i32 .eqz,.if_ (.result none) yes no])
      (s,f,[const32 x,test,branch]) := by
    exact reduce_append (Reduce.getLocal saved) [test,branch]
  have value : Int.ieqz x = decide (x=BitVec.ofNat 32 0) := by
    by_cases zero : x=BitVec.ofNat 32 0
    · subst x; rfl
    · have flip : BitVec.ofNat 32 0 ≠ x := Ne.symm zero
      simp [Int.ieqz,Int.ieq,Int.zero,zero,flip]
  have testStep : ReduceTuple (s,f,[const32 x,test,branch])
      (s,f,[const32 (wasmBool (decide (x=BitVec.ofNat 32 0))),branch]) := by
    simpa only [ReduceTuple,test,value,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c := x))) [branch]
  have choose : ReduceTuple (s,f,[const32 (wasmBool (decide (x=BitVec.ofNat 32 0))),branch])
      (s,f,[.basic (.block (.result none) (if x=BitVec.ofNat 32 0 then yes else no))]) := by
    by_cases zero : x=BitVec.ofNat 32 0
    · simpa [ReduceTuple,zero,wasmBool,const32,branch,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifTrue (n := (1 : I32)) (tf := .result none)
          (e1s := yes) (e2s := no) (by decide)))
    · simpa [ReduceTuple,zero,wasmBool,const32,branch,Int.one,Int.zero] using
        (Reduce.simple (ReduceSimple.ifFalse (n := (0 : I32)) (tf := .result none)
          (e1s := yes) (e2s := no) rfl))
  exact .tail (.tail (.tail .refl read) testStep) choose

/-- Original NUL branch computes the packed result and retains its explicit return instruction. -/
theorem name_return_execution (s : StoreRecord) (f : Frame) (registers : I32)
    (saved : f.locs[1]? = some (.int32 registers)) :
    ReduceTrans (s,f,toEList PrintBody.nameReturn)
      (s,f,[const32 (registers &&& (-256 : I32)),.basic .return_]) := by
  let mask : I32 := -256
  let join : AdministrativeInstruction := .basic (.binop .i32 (.i .and))
  have read : ReduceTuple (s,f,toEList PrintBody.nameReturn)
      (s,f,[const32 registers,const32 mask,join,.basic .return_]) := by
    exact reduce_append (Reduce.getLocal saved) [const32 mask,join,.basic .return_]
  have step : Reduce s f [const32 registers,const32 mask,join]
      s f [const32 (registers &&& mask)] := .simple (.binopSuccess rfl rfl rfl rfl)
  exact .tail (.tail .refl read) (reduce_append step [.basic .return_])

/-- Actual NUL return unwinds the branch label and native function frame in one legal step. -/
theorem name_native_early_return (s : StoreRecord) (caller f : Frame) (registers : I32)
    (rest : List AdministrativeInstruction) :
    Reduce s caller [.local 1 f [.label 1 []
      ([.label 0 [] [const32 (registers &&& (-256 : I32)),.basic .return_]] ++ rest)]]
      s caller [const32 (registers &&& (-256 : I32))] := by
  apply Reduce.simple
  exact ReduceSimple.return_ 2 (.rec_ [] 1 [] (.rec_ [] 0 [] (.base [] []) rest) [])
    (by simp [constList,isConst,const32]) rfl (by simp [lfilled,lfill,constList,const32])

/-- The non-NUL path executes the actual empty block exit and reaches the recursive suffix. -/
theorem name_nonzero_check (s : StoreRecord) (f : Frame) (byte : I32)
    (saved : f.locs[2]? = some (.int32 byte)) (nonzero : byte ≠ BitVec.ofNat 32 0) :
    ReduceTrans (s,f,toEList PrintBody.nameCheck) (s,f,[]) := by
  have selected := local_zero_if s f 2 byte PrintBody.nameReturn [] saved
  have selected' : ReduceTrans (s,f,toEList PrintBody.nameCheck)
      (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [PrintBody.nameCheck,nonzero,ite_false] using selected
  exact selected'.trans (void_block_execution (show ReduceTrans (s,f,[]) (s,f,[]) from .refl))

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.name_guard_execution
#print axioms SectorLisp.WasmBridge.local_zero_if
#print axioms SectorLisp.WasmBridge.name_return_execution
#print axioms SectorLisp.WasmBridge.name_native_early_return
#print axioms SectorLisp.WasmBridge.name_nonzero_check
