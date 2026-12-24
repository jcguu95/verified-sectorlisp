import SectorLispWasm.PutControl
import SectorLispWasm.Guards

namespace SectorLisp.WasmBridge
open Wasm

def readKeyCheck (op : RelopI) (limit code : I32) : Wasm.Expr :=
  [.getLocal 0,.const (.int32 limit),.relop .i32 (.i op),
    .const (.int32 code),.const (.int32 0),.call 5]
def readKeyCache : Wasm.Expr := [.getLocal 0,.setGlobal 7]
def readKeyEvent : Wasm.Expr := [.const (.int32 0),.getLocal 0,
  .const (.int32 0),.const (.int32 0),.call 2]
def readKeyEcho : Wasm.Expr := [.getLocal 0,.call 24]
def readKeySelection : Wasm.Expr := [.getLocal 0,.const (.int32 13),.relop .i32 (.i .eq),
  .if_ (.result (some .i32)) [.const (.int32 10)] [.getLocal 0]]

theorem read_key_code_parts : IoBody.readKey = [.call 0,.setLocal 0] ++
    readKeyCheck (.ge .s) 0 7 ++ readKeyCheck (.le .u) 127 8 ++
    readKeyCache ++ readKeyEvent ++ readKeyEcho ++ readKeySelection := rfl

/-- Execute the actual local/constant comparison and successful native require5.
The comparison premise is a property of the input word, not an execution premise. -/
theorem read_key_check_execution (s : StoreRecord) (f : Frame) (key limit code : I32)
    (op : RelopI) (address : Nat)
    (saved : f.locs[0]? = some (.int32 key))
    (comparison : appRelop (.i op) (.int32 key) (.int32 limit) = true)
    (binding : f.inst.funcs[5]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList (readKeyCheck op limit code)) (s,f,[]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i op))
  let rest : List AdministrativeInstruction := [const32 code,const32 0,.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList (readKeyCheck op limit code))
      (s,f,[const32 key,const32 limit,cmp] ++ rest) := by
    exact reduce_append (Reduce.getLocal saved) ([const32 limit,cmp] ++ rest)
  have compare : ReduceTuple (s,f,[const32 key,const32 limit,cmp] ++ rest)
      (s,f,[const32 1] ++ rest) := by
    simpa only [ReduceTuple,cmp,comparison,wasmBool,ite_true,Int.one,BitVec.ofNat_eq_ofNat,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 key) (v2 := .int32 limit)
        (t := .i32) (op := .i op) rfl rfl rfl)) rest
  have guardPath : ReduceTrans (s,f,toEList (readKeyCheck op limit code))
      (s,f,[const32 1,const32 code,const32 0,.basic (.call 5)]) := .tail (.tail .refl read) compare
  exact guardPath.trans
    (require_call_execution s f f.inst address 1 code 0 binding closure (by decide))

/-- ASCII supplies both real signed and unsigned guards. -/
theorem read_key_ascii_checks (key : I32) (ascii : key.toNat ≤ 127) :
    appRelop (.i (.ge .s)) (.int32 key) (.int32 0) = true ∧
    appRelop (.i (.le .u)) (.int32 key) (.int32 127) = true := by
  have nonnegative : 0 ≤ key.toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt]
    · omega
    · omega
  constructor
  · simp [appRelop,appRelopI,Int.igeS,BitVec.slt,nonnegative]
  · simp [appRelop,appRelopI,Int.ileU,BitVec.ult,ascii]

/-- Execute the typed result branch of read_key25, preserving raw CR in cache separately. -/
theorem read_key_selection_execution (s : StoreRecord) (f : Frame) (key : I32)
    (saved : f.locs[0]? = some (.int32 key)) :
    ReduceTrans (s,f,toEList readKeySelection) (s,f,[const32 (normalizedCharacter key)]) := by
  have selected := local_eq_if_typed s f 0 key 13 (.result (some .i32))
    [.const (.int32 10)] [.getLocal 0] saved
  have branch : ReduceTrans
      (s,f,toEList (if key=13 then [.const (.int32 10)] else [.getLocal 0]))
      (s,f,[const32 (normalizedCharacter key)]) := by
    by_cases cr : key=13
    · simpa only [cr,ite_true,toEList,List.map_cons,List.map_nil,normalizedCharacter,const32] using
        (show ReduceTrans (s,f,[const32 10]) (s,f,[const32 10]) from .refl)
    · simpa only [cr,ite_false,toEList,List.map_cons,List.map_nil,normalizedCharacter,const32] using
        (show ReduceTrans (s,f,[.basic (.getLocal 0)]) (s,f,[const32 key]) from
          .tail .refl (Reduce.getLocal saved))
  exact selected.trans (value_block_execution branch)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.read_key_code_parts
#print axioms SectorLisp.WasmBridge.read_key_check_execution
#print axioms SectorLisp.WasmBridge.read_key_ascii_checks
#print axioms SectorLisp.WasmBridge.read_key_selection_execution
