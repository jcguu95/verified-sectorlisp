import SectorLispWasm.EnsureArithmetic
import SectorLispWasm.MemoryGrowth
import SectorLispWasm.Guards

namespace SectorLisp.WasmBridge
open Wasm

private def growCode : List AdministrativeInstruction :=
  [.basic (.getLocal 1),.basic (.currentMemory 0),.basic (.binop .i32 (.i .sub)),
   .basic (.growMemory 0),.basic (.setLocal 2)]

private def checkCode : List AdministrativeInstruction :=
  [.basic (.getLocal 2),const32 (-1),.basic (.relop .i32 (.i .ne)),
   const32 18,.basic (.getLocal 0),.basic (.call 5)]

/-- Full successful growth arm, including checking memory.grow's returned old page count. -/
theorem ensure_growth_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (pages old requireAddress : Nat) (finish : I32)
    (pageLocal : f.locs[1]? = some (.int32 (BitVec.ofNat 32 pages)))
    (endLocal : f.locs[0]? = some (.int32 finish)) (locals : 2 < f.locs.length)
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (wholePages : lengthMem m = old*pageSize) (address : m.type.address = .i32)
    (oldFits : old < 65536) (pageFits : pages < 65536) (larger : old ≤ pages)
    (capacity : memSize m+(pages-old) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (memSize m+(pages-old) ≤ ·) = true)
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList EnsureBody.growth)
      (updSMem s (updateListAt s.mems 0 (grownMemory m (pages-old))),
        setLocalFrame f 2 (.int32 (BitVec.ofNat 32 old)),[]) := by
  let pw := BitVec.ofNat 32 pages
  let ow := BitVec.ofNat 32 old
  let sub : AdministrativeInstruction := .basic (.binop .i32 (.i .sub))
  let grow : AdministrativeInstruction := .basic (.growMemory 0)
  let put : AdministrativeInstruction := .basic (.setLocal 2)
  let f2 := setLocalFrame f 2 (.int32 ow)
  let s2 := updSMem s (updateListAt s.mems 0 (grownMemory m (pages-old)))
  have oldWord : ow.toNat = old := Nat.mod_eq_of_lt (by omega)
  have subtraction : pw-ow = BitVec.ofNat 32 (pages-old) :=
    BitVec.ofNat_sub_ofNat_of_le pages old (by omega) larger
  have size : memSize m = old := by simp [memSize,wholePages,pageSize]
  have h1 : ReduceTuple (s,f,growCode)
      (s,f,[const32 pw,.basic (.currentMemory 0),sub,grow,put]) := by
    simpa only [ReduceTuple,growCode,pw,const32,sub,grow,put,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal pageLocal) [.basic (.currentMemory 0),sub,grow,put]
  have h2 : ReduceTuple (s,f,[const32 pw,.basic (.currentMemory 0),sub,grow,put])
      (s,f,[const32 pw,const32 ow,sub,grow,put]) := by
    simpa only [ReduceTuple,ow,List.cons_append,List.nil_append] using
      reduce_context (memory_size_step s f m old memoryBinding memoryLookup wholePages (by omega) address)
        [const32 pw] [sub,grow,put] rfl
  have h3 : ReduceTuple (s,f,[const32 pw,const32 ow,sub,grow,put])
      (s,f,[const32 (BitVec.ofNat 32 (pages-old)),grow,put]) := by
    simpa only [ReduceTuple,sub,subtraction,List.cons_append,List.nil_append] using
      reduce_append (sub_step s f pw ow) [grow,put]
  have h4 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (pages-old)),grow,put])
      (s2,f,[const32 ow,put]) := by
    simpa only [ReduceTuple,s2,ow,grow,size,List.cons_append,List.nil_append] using
      reduce_append (memory_grow_step s f m (pages-old) memoryBinding memoryLookup
        (by omega) (by rw [size]; omega) capacity maximum) [put]
  have h5 : ReduceTuple (s2,f,[const32 ow,put]) (s2,f2,[]) := Reduce.setLocal rfl locals rfl
  have growExec : ReduceTrans (s,f,growCode) (s2,f2,[]) :=
    .tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5
  let rel : AdministrativeInstruction := .basic (.relop .i32 (.i .ne))
  let getEnd : AdministrativeInstruction := .basic (.getLocal 0)
  let call : AdministrativeInstruction := .basic (.call 5)
  have c1 : ReduceTuple (s2,f2,checkCode)
      (s2,f2,[const32 ow,const32 (-1),rel,const32 18,getEnd,call]) := by
    have local2 : f2.locs[2]? = some (.int32 ow) := by simp [f2,setLocalFrame,locals]
    simpa only [ReduceTuple,checkCode,rel,getEnd,call,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal local2) [const32 (-1),rel,const32 18,getEnd,call]
  have notFailure : ow ≠ (-1 : I32) := by
    intro he
    have ht := congrArg BitVec.toNat he
    rw [oldWord] at ht
    change old = 4294967295 at ht
    omega
  have neq : wasmBool (appRelop (.i .ne) (.int32 ow) (.int32 (-1))) = (1 : I32) := by
    simp [appRelop,appRelopI,Int.ine,Int.ieq,wasmBool]
    exact notFailure
  have c2 : ReduceTuple (s2,f2,[const32 ow,const32 (-1),rel,const32 18,getEnd,call])
      (s2,f2,[const32 1,const32 18,getEnd,call]) := by
    simpa only [ReduceTuple,rel,const32,neq,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 ow) (v2 := .int32 (-1))
        (t := .i32) (op := .i .ne) rfl rfl rfl)) [const32 18,getEnd,call]
  have c3 : ReduceTuple (s2,f2,[const32 1,const32 18,getEnd,call])
      (s2,f2,[const32 1,const32 18,const32 finish,call]) := by
    have end2 : f2.locs[0]? = some (.int32 finish) := by
      simpa only [f2,setLocalFrame_other _ 2 0 _ (by decide)] using endLocal
    simpa only [ReduceTuple,getEnd,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal end2) [const32 1,const32 18] [call] rfl
  have checks : ReduceTrans (s2,f2,checkCode)
      (s2,f2,[const32 1,const32 18,const32 finish,.basic (.call 5)]) :=
    .tail (.tail (.tail .refl c1) c2) c3
  have passed := require_call_execution s2 f2 f.inst requireAddress 1 18 finish
    requireBinding requireClosure (by decide)
  have growFirst : ReduceTrans (s,f,growCode ++ checkCode) (s2,f2,checkCode) := by
    simpa only [List.nil_append] using reduceTrans_append growExec checkCode
  have shape : toEList EnsureBody.growth = growCode ++ checkCode := rfl
  rw [shape]
  exact (growFirst.trans checks).trans passed

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensure_growth_execution
