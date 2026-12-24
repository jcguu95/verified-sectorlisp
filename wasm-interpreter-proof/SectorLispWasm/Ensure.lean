import SectorLispWasm.EnsureGrowth
import SectorLispWasm.Control

namespace SectorLisp.WasmBridge
open Wasm

/-- Original comparison/branch suffix, shared by both ensure paths. -/
def ensureCondition : List AdministrativeInstruction :=
  [.basic (.getLocal 1),.basic (.currentMemory 0),.basic (.relop .i32 (.i (.gt .u))),
   .basic (.if_ (.result none) EnsureBody.growth [])]

theorem ensure_condition_execution (s : StoreRecord) (f : Frame) (m : Memory) (pages old : Nat)
    (pageLocal : f.locs[1]? = some (.int32 (BitVec.ofNat 32 pages)))
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (wholePages : lengthMem m = old*pageSize) (address : m.type.address = .i32)
    (oldFits : old < 65536) (pageFits : pages < 65536) :
    ReduceTrans (s,f,ensureCondition)
      (s,f,[const32 (wasmBool (decide (old < pages))),
        .basic (.if_ (.result none) EnsureBody.growth [])]) := by
  let pw := BitVec.ofNat 32 pages
  let ow := BitVec.ofNat 32 old
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.gt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) EnsureBody.growth [])
  have h1 : ReduceTuple (s,f,ensureCondition)
      (s,f,[const32 pw,.basic (.currentMemory 0),cmp,branch]) := by
    simpa only [ReduceTuple,ensureCondition,pw,const32,cmp,branch,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal pageLocal) [.basic (.currentMemory 0),cmp,branch]
  have h2 : ReduceTuple (s,f,[const32 pw,.basic (.currentMemory 0),cmp,branch])
      (s,f,[const32 pw,const32 ow,cmp,branch]) := by
    simpa only [ReduceTuple,ow,List.cons_append,List.nil_append] using
      reduce_context (memory_size_step s f m old binding found wholePages (by omega) address)
        [const32 pw] [cmp,branch] rfl
  have pn : pw.toNat = pages := Nat.mod_eq_of_lt (by omega)
  have on : ow.toNat = old := Nat.mod_eq_of_lt (by omega)
  have comparison : appRelop (.i (.gt .u)) (.int32 pw) (.int32 ow) = decide (old < pages) := by
    change decide (ow.toNat < pw.toNat) = _
    rw [pn,on]
  have h3 : ReduceTuple (s,f,[const32 pw,const32 ow,cmp,branch])
      (s,f,[const32 (wasmBool (decide (old < pages))),branch]) := by
    simpa only [ReduceTuple,cmp,const32,comparison,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 pw) (v2 := .int32 ow)
        (t := .i32) (op := .i (.gt .u)) rfl rfl rfl)) [branch]
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- Concrete memory/store result, retaining the no-growth path exactly. -/
def ensureStore (s : StoreRecord) (m : Memory) (finish : I32) : StoreRecord :=
  if memSize m < ceilingPages finish.toNat then
    updSMem s (updateListAt s.mems 0 (grownMemory m (ceilingPages finish.toNat-memSize m)))
  else s

def ensureFrame (f : Frame) (m : Memory) (finish : I32) : Frame :=
  let f1 := setLocalFrame f 1 (.int32 (ensurePageWord finish))
  if memSize m < ceilingPages finish.toNat then
    setLocalFrame f1 2 (.int32 (BitVec.ofNat 32 (memSize m))) else f1

/-- Full actual ensure body; both the existing-capacity and successful-growth paths are proved. -/
theorem ensure_body_execution (s : StoreRecord) (f : Frame) (m : Memory) (finish : I32)
    (old requireAddress : Nat)
    (endLocal : f.locs[0]? = some (.int32 finish)) (locals : 2 < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (wholePages : lengthMem m = old*pageSize) (address : m.type.address = .i32) (oldFits : old < 65536)
    (nowrap : finish.toNat+65535 < 4294967296)
    (capacity : max old (ceilingPages finish.toNat) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (max old (ceilingPages finish.toNat) ≤ ·) = true)
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList EnsureBody.body) (ensureStore s m finish,ensureFrame f m finish,[]) := by
  let pages := ceilingPages finish.toNat
  let f1 := setLocalFrame f 1 (.int32 (ensurePageWord finish))
  have size : memSize m = old := by simp [memSize,wholePages,pageSize]
  have pf : pages < 65536 := ceilingPages_fits finish nowrap
  have pageWord : ensurePageWord finish = BitVec.ofNat 32 pages := by
    apply BitVec.eq_of_toNat_eq
    rw [ensurePageWord_toNat finish nowrap]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have local1 : f1.locs[1]? = some (.int32 (BitVec.ofNat 32 pages)) := by
    simp only [f1,setLocalFrame,pageWord]
    exact List.getElem?_set_self (by omega)
  have local0 : f1.locs[0]? = some (.int32 finish) := by
    simpa only [f1,setLocalFrame_other _ 1 0 _ (by decide)] using endLocal
  have localCount : 2 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have arithmetic := ensure_prefix_execution s f finish endLocal (by omega)
  have arithmetic' : ReduceTrans (s,f,toEList EnsureBody.prefixCode ++ ensureCondition)
      (s,f1,ensureCondition) := by
    simpa only [List.nil_append] using reduceTrans_append arithmetic ensureCondition
  have condition := ensure_condition_execution s f1 m pages old local1 binding found wholePages address oldFits pf
  have bodyShape : toEList EnsureBody.body = toEList EnsureBody.prefixCode ++ ensureCondition := by
    simp only [EnsureBody.body,toEList,List.map_append,ensureCondition,List.map_cons,List.map_nil]
  rw [bodyShape]
  by_cases grow : old < pages
  · have choose : ReduceTuple
        (s,f1,[const32 (wasmBool (decide (old < pages))),.basic (.if_ (.result none) EnsureBody.growth [])])
        (s,f1,[.basic (.block (.result none) EnsureBody.growth)]) := by
      simpa [ReduceTuple,grow,wasmBool,const32,Int.one,Int.zero] using
        (Reduce.simple (s := s) (f := f1) (ReduceSimple.ifTrue (n := 1) (by decide)
          (tf := .result none) (e1s := EnsureBody.growth) (e2s := [])))
    have cap : memSize m+(pages-old) ≤ m.type.address.pageLimit := by
      have eq : memSize m+(pages-old) = max old pages := by rw [size]; omega
      rw [eq]; exact capacity
    have mx : m.type.limits.max.all (memSize m+(pages-old) ≤ ·) = true := by
      have eq : memSize m+(pages-old) = max old pages := by rw [size]; omega
      rw [eq]; exact maximum
    have growth := ensure_growth_execution s f1 m pages old requireAddress finish local1 local0 localCount
      binding found wholePages address oldFits pf (by omega) cap mx requireBinding requireClosure
    have block := void_block_execution growth
    have path := ((arithmetic'.trans condition).tail choose).trans block
    have hc : old < ceilingPages finish.toNat := grow
    simpa [ReduceTrans,ensureStore,ensureFrame,size,hc,f1,pages] using path
  · have choose : ReduceTuple
        (s,f1,[const32 (wasmBool (decide (old < pages))),.basic (.if_ (.result none) EnsureBody.growth [])])
        (s,f1,[.basic (.block (.result none) [])]) := by
      simpa [ReduceTuple,grow,wasmBool,const32,Int.one,Int.zero] using
        (Reduce.simple (s := s) (f := f1) (ReduceSimple.ifFalse (n := 0) rfl
          (tf := .result none) (e1s := EnsureBody.growth) (e2s := [])))
    have empty : ReduceTrans (s,f1,toEList ([] : Wasm.Expr)) (s,f1,[]) := .refl
    have block := void_block_execution empty
    have path := ((arithmetic'.trans condition).tail choose).trans block
    have hc : ¬old < ceilingPages finish.toNat := grow
    simpa [ReduceTrans,ensureStore,ensureFrame,size,hc,f1,pages] using path

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensure_condition_execution
#print axioms SectorLisp.WasmBridge.ensure_body_execution
