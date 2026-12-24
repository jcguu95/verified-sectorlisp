import SectorLispWasm.CopyCorrect
import SectorLispWasm.MoveCompact

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def collectCallFrame (inst : Instance) (mark p : I32) : Frame :=
  {inst := inst, locs := [.int32 mark,.int32 p] ++ nZeros [.i32,.i32,.i32,.i32,.i32,.i32]}
def collectBaseFrame (f : Frame) (base : Nat) : Frame := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 base))
def collectResultFrame (f : Frame) (root : I32) (count : Nat) : Frame :=
  setLocalFrame (setLocalFrame f 3 (.int32 root)) 4 (.int32 (BitVec.ofNat 32 count))
def collectArgs : Wasm.Expr := [.getLocal 0,.getLocal 2,.getLocal 1]
def collectAfterCopy : Wasm.Expr := [.setLocal 3,.getGlobal 1,.getLocal 2,.binop .i32 (.i .sub),.setLocal 4]

theorem collect_entry_shape : CollectBody.entryCode =
    [.getGlobal 1,.setLocal 2] ++ collectArgs ++ [.call 15] ++ collectAfterCopy := rfl

/-- Actual global read/local save at the collector entry. -/
theorem collect_save_base (s : StoreRecord) (f : Frame) (base : Nat) (g : Global)
    (binding : f.inst.globs[1]? = some 1) (found : s.globals[1]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 base)) (locals : 2 < f.locs.length) :
    ReduceTrans (s,f,toEList [.getGlobal 1,.setLocal 2]) (s,collectBaseFrame f base,[]) := by
  have read : ReduceTuple (s,f,toEList [.getGlobal 1,.setLocal 2])
      (s,f,[const32 (BitVec.ofNat 32 base),.basic (.setLocal 2)]) := by
    simpa only [toEList,List.map_cons,List.map_nil,ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 1 1 g binding found) [.basic (.setLocal 2)]
  have save : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 base),.basic (.setLocal 2)])
      (s,collectBaseFrame f base,[]) := Reduce.setLocal rfl locals rfl
  exact .tail (.tail .refl read) save

/-- Original argument reads supply the already-proved full native copier. -/
theorem collect_arguments (s : StoreRecord) (f : Frame) (mark base : Nat) (p : Ptr)
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)))
    (input : f.locs[1]? = some (.int32 (runtimeWord p))) :
    ReduceTrans (s,f,toEList collectArgs)
      (s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),const32 (runtimeWord p)]) := by
  have h1 : ReduceTuple (s,f,toEList collectArgs)
      (s,f,[const32 (BitVec.ofNat 32 mark),.basic (.getLocal 2),.basic (.getLocal 1)]) := by
    simpa only [collectArgs,toEList,List.map_cons,List.map_nil,ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal marker) [.basic (.getLocal 2),.basic (.getLocal 1)]
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 mark),.basic (.getLocal 2),.basic (.getLocal 1)])
      (s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),.basic (.getLocal 1)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal saved) [const32 (BitVec.ofNat 32 mark)] [.basic (.getLocal 1)] rfl
  have h3 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),.basic (.getLocal 1)])
      (s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),const32 (runtimeWord p)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal input) [const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base)] []
        (by simp [constList,isConst,const32])
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- Save the exact copier return and compute the copied cell count by actual unsigned word subtraction. -/
theorem collect_finish_copy (s : StoreRecord) (f : Frame) (base next : Nat) (root : I32) (g : Global)
    (binding : f.inst.globs[1]? = some 1) (found : s.globals[1]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 next))
    (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base))) (locals : 4 < f.locs.length)
    (fits : base < 4294967296) (order : base ≤ next) :
    ReduceTrans (s,f,[const32 root] ++ toEList collectAfterCopy)
      (s,collectResultFrame f root (next-base),[]) := by
  let f1 := setLocalFrame f 3 (.int32 root)
  let rest := toEList [.getGlobal 1,.getLocal 2,.binop .i32 (.i .sub),.setLocal 4]
  have put : ReduceTuple (s,f,[const32 root] ++ toEList collectAfterCopy) (s,f1,rest) := by
    simpa only [collectAfterCopy,rest,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,ReduceTuple,const32] using
      reduce_append (Reduce.setLocal (s := s) (f := f) (f' := f1) (i := 3) (v := .int32 root) rfl (by omega) rfl) rest
  have saved1 : f1.locs[2]? = some (.int32 (BitVec.ofNat 32 base)) :=
    (setLocalFrame_other f 3 2 (.int32 root) (by decide)).trans saved
  have h1 : ReduceTuple (s,f1,rest)
      (s,f1,[const32 (BitVec.ofNat 32 next),.basic (.getLocal 2),.basic (.binop .i32 (.i .sub)),.basic (.setLocal 4)]) := by
    simpa only [rest,toEList,List.map_cons,List.map_nil,ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f1 1 1 g binding found)
        [.basic (.getLocal 2),.basic (.binop .i32 (.i .sub)),.basic (.setLocal 4)]
  have h2 : ReduceTuple
      (s,f1,[const32 (BitVec.ofNat 32 next),.basic (.getLocal 2),.basic (.binop .i32 (.i .sub)),.basic (.setLocal 4)])
      (s,f1,[const32 (BitVec.ofNat 32 next),const32 (BitVec.ofNat 32 base),.basic (.binop .i32 (.i .sub)),.basic (.setLocal 4)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal saved1) [const32 (BitVec.ofNat 32 next)]
        [.basic (.binop .i32 (.i .sub)),.basic (.setLocal 4)] rfl
  have h3 : ReduceTuple
      (s,f1,[const32 (BitVec.ofNat 32 next),const32 (BitVec.ofNat 32 base),.basic (.binop .i32 (.i .sub)),.basic (.setLocal 4)])
      (s,f1,[const32 (BitVec.ofNat 32 (next-base)),.basic (.setLocal 4)]) := by
    simpa only [ReduceTuple,BitVec.ofNat_sub_ofNat_of_le (w := 32) next base fits order,List.cons_append,List.nil_append] using
      reduce_append (sub_step s f1 (BitVec.ofNat 32 next) (BitVec.ofNat 32 base)) [.basic (.setLocal 4)]
  have h4 : ReduceTuple (s,f1,[const32 (BitVec.ofNat 32 (next-base)),.basic (.setLocal 4)])
      (s,collectResultFrame f root (next-base),[]) :=
    Reduce.setLocal rfl (by simpa [f1,setLocalFrame] using locals) rfl
  exact .tail (.tail (.tail (.tail (.tail .refl put) h1) h2) h3) h4

/-- Original collector suffix updates the actual count and returns the saved adjusted root. -/
theorem collect_suffix (s : StoreRecord) (f : Frame) (mark count : Nat) (root : I32) (g : Global)
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (savedCount : f.locs[4]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedRoot : f.locs[3]? = some (.int32 root))
    (binding : f.inst.globs[1]? = some 1) (found : s.globals[1]? = some g) :
    ReduceTrans (s,f,toEList CollectBody.suffix)
      (writeGlobal s 1 g (.int32 (BitVec.ofNat 32 (mark+count))),f,[const32 root]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setGlobal 1)
  let get : AdministrativeInstruction := .basic (.getLocal 3)
  have h1 : ReduceTuple (s,f,toEList CollectBody.suffix)
      (s,f,[const32 (BitVec.ofNat 32 mark),.basic (.getLocal 4),add,put,get]) := by
    simpa only [CollectBody.suffix,toEList,List.map_cons,List.map_nil,add,put,get,ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal marker) [.basic (.getLocal 4),add,put,get]
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 mark),.basic (.getLocal 4),add,put,get])
      (s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 count),add,put,get]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal savedCount) [const32 (BitVec.ofNat 32 mark)] [add,put,get] rfl
  have h3 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 count),add,put,get])
      (s,f,[const32 (BitVec.ofNat 32 (mark+count)),put,get]) := by
    simpa only [ReduceTuple,add,BitVec.ofNat_add,List.cons_append,List.nil_append] using
      reduce_append (add_step s f (BitVec.ofNat 32 mark) (BitVec.ofNat 32 count)) [put,get]
  have h4 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (mark+count)),put,get])
      (writeGlobal s 1 g (.int32 (BitVec.ofNat 32 (mark+count))),f,[get]) := by
    simpa only [ReduceTuple,put,const32,List.cons_append,List.nil_append] using
      reduce_append (global_write_step s f 1 1 g (.int32 (BitVec.ofNat 32 (mark+count))) binding found) [get]
  have h5 : ReduceTuple (writeGlobal s 1 g (.int32 (BitVec.ofNat 32 (mark+count))),f,[get])
      (writeGlobal s 1 g (.int32 (BitVec.ofNat 32 (mark+count))),f,[const32 root]) := Reduce.getLocal savedRoot
  exact .tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5

/-- Concrete entry/result locals survive the copier call and feed the movement loop. -/
theorem collect_frame_locals (inst : Instance) (mark base : Nat) (p : Ptr) (root : I32) (count : Nat) :
    let f := collectBaseFrame (collectCallFrame inst (BitVec.ofNat 32 mark) (runtimeWord p)) base
    let f' := collectResultFrame f root count
    f.inst = inst ∧ f'.inst = inst ∧ 7 < f'.locs.length ∧
    f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) ∧
    f.locs[1]? = some (.int32 (runtimeWord p)) ∧
    f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)) ∧
    f'.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) ∧
    f'.locs[2]? = some (.int32 (BitVec.ofNat 32 base)) ∧
    f'.locs[3]? = some (.int32 root) ∧
    f'.locs[4]? = some (.int32 (BitVec.ofNat 32 count)) ∧ f'.locs[5]? = some (.int32 0) := by
  simp [collectBaseFrame,collectCallFrame,collectResultFrame,setLocalFrame,nZeros,bitzero]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.collect_entry_shape
#print axioms SectorLisp.WasmBridge.collect_save_base
#print axioms SectorLisp.WasmBridge.collect_arguments
#print axioms SectorLisp.WasmBridge.collect_finish_copy
#print axioms SectorLisp.WasmBridge.collect_suffix
#print axioms SectorLisp.WasmBridge.collect_frame_locals
