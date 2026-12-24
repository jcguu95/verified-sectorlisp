import SectorLispWasm.ListPrefix

namespace SectorLisp.WasmBridge
open Wasm

def listHead : Wasm.Expr := [.getLocal 3,.getLocal 2,.getLocal 1,.call 32,.call 34,.setLocal 5]
def listConsBranch : Wasm.Expr := [.const (.int32 36),.call 3,.getLocal 4,.const (.int32 32),.getLocal 5,.call 35,.return_]
def listConsCheck : Wasm.Expr := [.getLocal 4,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.if_ (.result none) listConsBranch []]
def listNilBranch : Wasm.Expr := [.const (.int32 35),.call 3,.getLocal 5,.const (.int32 41),.call 32,.return_]
def listNilCheck : Wasm.Expr := [.getLocal 4,.testop .i32 .eqz,.if_ (.result none) listNilBranch []]
def listDotted : Wasm.Expr := [.const (.int32 37),.call 3,.getLocal 4,.getLocal 5,.const (.int32 249),
  .call 32,.call 34,.const (.int32 41),.call 32]

theorem list_after_fields_exact : listAfterFields = listHead ++ listConsCheck ++ listNilCheck ++ listDotted := rfl

/-- Three original local reads prepare the nested native put32/object34 calls. -/
theorem list_head_arguments (s : StoreRecord) (f : Frame) (head registers marker : I32)
    (savedHead : f.locs[3]? = some (.int32 head)) (savedRegisters : f.locs[2]? = some (.int32 registers))
    (savedMarker : f.locs[1]? = some (.int32 marker)) :
    ReduceTrans (s,f,toEList listHead)
      (s,f,[const32 head,const32 registers,const32 marker,.basic (.call 32),.basic (.call 34),.basic (.setLocal 5)]) := by
  let rest : List AdministrativeInstruction := [.basic (.call 32),.basic (.call 34),.basic (.setLocal 5)]
  have headRead : ReduceTuple (s,f,toEList listHead)
      (s,f,[const32 head,.basic (.getLocal 2),.basic (.getLocal 1)] ++ rest) := by
    simpa only [ReduceTuple,listHead,toEList,List.map_cons,List.map_nil,const32,rest,List.cons_append,List.nil_append,List.singleton_append,List.append] using
      reduce_append ((show Reduce s f [.basic (.getLocal 3)] s f [const32 head] from Reduce.getLocal savedHead)) ([.basic (.getLocal 2),.basic (.getLocal 1),.basic (.call 32),.basic (.call 34),.basic (.setLocal 5)] : List AdministrativeInstruction)
  have regRead : ReduceTuple (s,f,[const32 head,.basic (.getLocal 2),.basic (.getLocal 1)] ++ rest)
      (s,f,[const32 head,const32 registers,.basic (.getLocal 1)] ++ rest) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append,List.append_assoc,List.singleton_append,List.append] using
      reduce_context ((show Reduce s f [.basic (.getLocal 2)] s f [const32 registers] from Reduce.getLocal savedRegisters)) [const32 head] ([.basic (.getLocal 1),.basic (.call 32),.basic (.call 34),.basic (.setLocal 5)] : List AdministrativeInstruction) rfl
  have markerRead : ReduceTuple (s,f,[const32 head,const32 registers,.basic (.getLocal 1)] ++ rest)
      (s,f,[const32 head,const32 registers,const32 marker] ++ rest) :=
    reduce_context (Reduce.getLocal savedMarker) [const32 head,const32 registers] rest rfl
  exact .tail (.tail (.tail .refl headRead) regRead) markerRead

/-- Actual local read, unsigned comparison and if select the original void block. -/
theorem local_unsigned_if (s : StoreRecord) (f : Frame) (j : Nat) (x k : I32) (op : RelopI)
    (yes no : Wasm.Expr) (saved : f.locs[j]? = some (.int32 x)) :
    ReduceTrans (s,f,toEList [.getLocal j,.const (.int32 k),.relop .i32 (.i op),.if_ (.result none) yes no])
      (s,f,[.basic (.block (.result none) (if appRelop (.i op) (.int32 x) (.int32 k) then yes else no))]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i op))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) yes no)
  have read : ReduceTuple
      (s,f,toEList [.getLocal j,.const (.int32 k),.relop .i32 (.i op),.if_ (.result none) yes no])
      (s,f,[const32 x,const32 k,cmp,branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 k,cmp,branch]
  have compare : ReduceTuple (s,f,[const32 x,const32 k,cmp,branch])
      (s,f,[const32 (wasmBool (appRelop (.i op) (.int32 x) (.int32 k))),branch]) :=
    reduce_append (.simple (ReduceSimple.relop (v1 := .int32 x) (v2 := .int32 k)
      (t := .i32) (op := .i op) rfl rfl rfl)) [branch]
  have choose : ReduceTuple (s,f,[const32 (wasmBool (appRelop (.i op) (.int32 x) (.int32 k))),branch])
      (s,f,[.basic (.block (.result none) (if appRelop (.i op) (.int32 x) (.int32 k) then yes else no))]) := by
    cases h : appRelop (.i op) (.int32 x) (.int32 k)
    · simpa only [h,Bool.false_eq_true,ite_false,wasmBool,branch] using
        (show ReduceTuple (s,f,[const32 (BitVec.ofNat 32 0),branch])
          (s,f,[.basic (.block (.result none) no)]) from .simple (.ifFalse rfl))
    · simpa only [h,ite_true,wasmBool,branch] using
        (show ReduceTuple (s,f,[const32 (BitVec.ofNat 32 1),branch])
          (s,f,[.basic (.block (.result none) yes)]) from .simple (.ifTrue (by decide)))
  exact .tail (.tail (.tail .refl read) compare) choose

/-- The cell-tail check selects its exact recursive branch. -/
theorem list_cons_check (s : StoreRecord) (f : Frame) (tail : I32)
    (saved : f.locs[4]? = some (.int32 tail)) (cell : 32768 ≤ tail.toNat) :
    ReduceTrans (s,f,toEList listConsCheck) (s,f,[.basic (.block (.result none) listConsBranch)]) := by
  have cmp : appRelop (.i (.ge .u)) (.int32 tail) (.int32 (BitVec.ofNat 32 32768)) = true := by
    change (!decide (tail.toNat < 32768)) = true
    simp only [show ¬tail.toNat<32768 by omega,decide_false,Bool.not_false]
  simpa only [listConsCheck,BitVec.ofNat_eq_ofNat,cmp,ite_true] using
    local_unsigned_if s f 4 tail (BitVec.ofNat 32 32768) (.ge .u) listConsBranch [] saved

/-- Non-cell tails execute the original empty block exit before the NIL check. -/
theorem list_cons_false (s : StoreRecord) (f : Frame) (tail : I32)
    (saved : f.locs[4]? = some (.int32 tail)) (atom : tail.toNat < 32768) :
    ReduceTrans (s,f,toEList listConsCheck) (s,f,[]) := by
  have cmp : appRelop (.i (.ge .u)) (.int32 tail) (.int32 (BitVec.ofNat 32 32768)) = false := by
    change (!decide (tail.toNat < 32768)) = false
    simp only [atom,decide_true,Bool.not_true]
  have selected : ReduceTrans (s,f,toEList listConsCheck) (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [listConsCheck,BitVec.ofNat_eq_ofNat,cmp,Bool.false_eq_true,ite_false] using
      local_unsigned_if s f 4 tail (BitVec.ofNat 32 32768) (.ge .u) listConsBranch [] saved
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

theorem list_nil_check (s : StoreRecord) (f : Frame)
    (saved : f.locs[4]? = some (.int32 (BitVec.ofNat 32 0))) :
    ReduceTrans (s,f,toEList listNilCheck) (s,f,[.basic (.block (.result none) listNilBranch)]) := by
  simpa only [listNilCheck,ite_true] using local_zero_if s f 4 (BitVec.ofNat 32 0) listNilBranch [] saved

theorem list_nil_false (s : StoreRecord) (f : Frame) (tail : I32)
    (saved : f.locs[4]? = some (.int32 tail)) (nonzero : tail ≠ BitVec.ofNat 32 0) :
    ReduceTrans (s,f,toEList listNilCheck) (s,f,[]) := by
  have selected : ReduceTrans (s,f,toEList listNilCheck) (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [listNilCheck,nonzero,ite_false] using local_zero_if s f 4 tail listNilBranch [] saved
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- Original tail/space/middle reads reach the recursive native list35 call and explicit return. -/
theorem list_cons_arguments (s : StoreRecord) (f : Frame) (tail middle : I32)
    (savedTail : f.locs[4]? = some (.int32 tail)) (savedMiddle : f.locs[5]? = some (.int32 middle)) :
    ReduceTrans (s,f,toEList [.getLocal 4,.const (.int32 32),.getLocal 5,.call 35,.return_])
      (s,f,[const32 tail,const32 32,const32 middle,.basic (.call 35),.basic .return_]) := by
  have first : ReduceTuple (s,f,toEList [.getLocal 4,.const (.int32 32),.getLocal 5,.call 35,.return_])
      (s,f,[const32 tail,const32 32,.basic (.getLocal 5),.basic (.call 35),.basic .return_]) :=
    reduce_append (Reduce.getLocal savedTail) [const32 32,.basic (.getLocal 5),.basic (.call 35),.basic .return_]
  have second : ReduceTuple (s,f,[const32 tail,const32 32,.basic (.getLocal 5),.basic (.call 35),.basic .return_])
      (s,f,[const32 tail,const32 32,const32 middle,.basic (.call 35),.basic .return_]) :=
    reduce_context (Reduce.getLocal savedMiddle) [const32 tail,const32 32] [.basic (.call 35),.basic .return_] rfl
  exact .tail (.tail .refl first) second

/-- Original NIL closing-put arguments, retaining the parent's early return. -/
theorem list_nil_arguments (s : StoreRecord) (f : Frame) (middle : I32)
    (saved : f.locs[5]? = some (.int32 middle)) :
    ReduceTrans (s,f,toEList [.getLocal 5,.const (.int32 41),.call 32,.return_])
      (s,f,[const32 middle,const32 41,.basic (.call 32),.basic .return_]) :=
  .tail .refl (reduce_append (Reduce.getLocal saved) [const32 41,.basic (.call 32),.basic .return_])

/-- Original dotted-tail arguments reach put249/object34/put41 in the actual nested order. -/
theorem list_dotted_arguments (s : StoreRecord) (f : Frame) (tail middle : I32)
    (savedTail : f.locs[4]? = some (.int32 tail)) (savedMiddle : f.locs[5]? = some (.int32 middle)) :
    ReduceTrans (s,f,toEList [.getLocal 4,.getLocal 5,.const (.int32 249),.call 32,.call 34,.const (.int32 41),.call 32])
      (s,f,[const32 tail,const32 middle,const32 249,.basic (.call 32),.basic (.call 34),const32 41,.basic (.call 32)]) := by
  let rest : List AdministrativeInstruction := [const32 249,.basic (.call 32),.basic (.call 34),const32 41,.basic (.call 32)]
  have first : ReduceTuple
      (s,f,toEList [.getLocal 4,.getLocal 5,.const (.int32 249),.call 32,.call 34,.const (.int32 41),.call 32])
      (s,f,[const32 tail,.basic (.getLocal 5)] ++ rest) := by
    simpa only [ReduceTuple,toEList,List.map_cons,List.map_nil,const32,rest,List.cons_append,List.nil_append,List.singleton_append,List.append] using
      reduce_append ((show Reduce s f [.basic (.getLocal 4)] s f [const32 tail] from Reduce.getLocal savedTail)) ([.basic (.getLocal 5),const32 249,.basic (.call 32),.basic (.call 34),const32 41,.basic (.call 32)] : List AdministrativeInstruction)
  have second : ReduceTuple (s,f,[const32 tail,.basic (.getLocal 5)] ++ rest)
      (s,f,[const32 tail,const32 middle] ++ rest) :=
    reduce_context (Reduce.getLocal savedMiddle) [const32 tail] rest rfl
  exact .tail (.tail .refl first) second

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_after_fields_exact
#print axioms SectorLisp.WasmBridge.list_head_arguments
#print axioms SectorLisp.WasmBridge.local_unsigned_if
#print axioms SectorLisp.WasmBridge.list_cons_check
#print axioms SectorLisp.WasmBridge.list_cons_false
#print axioms SectorLisp.WasmBridge.list_nil_check
#print axioms SectorLisp.WasmBridge.list_nil_false
#print axioms SectorLisp.WasmBridge.list_cons_arguments
#print axioms SectorLisp.WasmBridge.list_nil_arguments
#print axioms SectorLisp.WasmBridge.list_dotted_arguments
