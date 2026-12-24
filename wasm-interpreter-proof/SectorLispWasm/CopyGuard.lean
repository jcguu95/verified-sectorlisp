import SectorLispWasm.CopyLoad

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual local/local unsigned comparison; the output is computed from the saved words. -/
theorem local_lt_execution (s : StoreRecord) (f : Frame) (j k : Nat) (a b : I32)
    (lhs : f.locs[j]? = some (.int32 a)) (rhs : f.locs[k]? = some (.int32 b)) :
    ReduceTrans (s,f,[.basic (.getLocal j),.basic (.getLocal k),.basic (.relop .i32 (.i (.lt .u)))])
      (s,f,[const32 (wasmBool (decide (a.toNat < b.toNat)))]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  have h1 : ReduceTuple
      (s,f,[.basic (.getLocal j),.basic (.getLocal k),cmp])
      (s,f,[const32 a,.basic (.getLocal k),cmp]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal lhs) [.basic (.getLocal k),cmp]
  have h2 : ReduceTuple (s,f,[const32 a,.basic (.getLocal k),cmp])
      (s,f,[const32 a,const32 b,cmp]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal rhs) [const32 a] [cmp] rfl
  have h3 : ReduceTuple (s,f,[const32 a,const32 b,cmp])
      (s,f,[const32 (wasmBool (decide (a.toNat < b.toNat)))]) :=
    .simple (ReduceSimple.relop (v1 := .int32 a) (v2 := .int32 b)
      (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- The actual old-index false branch continues to recursive copying. -/
theorem copy_old_false (s : StoreRecord) (f : Frame) (idx mark : I32)
    (saved : f.locs[3]? = some (.int32 idx)) (marker : f.locs[0]? = some (.int32 mark))
    (new : mark.toNat ≤ idx.toNat) :
    ReduceTrans (s,f,toEList CopyBody.oldCheck) (s,f,[]) := by
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) CopyBody.oldBranch [])
  have cmp := reduceTrans_append (local_lt_execution s f 3 0 idx mark saved marker) [branch]
  have zero : wasmBool (decide (idx.toNat < mark.toNat)) = (0 : I32) := by
    have no : ¬idx.toNat < mark.toNat := by omega
    simp only [no,decide_false]
    rfl
  have cmp' : ReduceTrans (s,f,toEList CopyBody.oldCheck) (s,f,[const32 0,branch]) := by
    simpa only [CopyBody.oldCheck,toEList,List.map_cons,List.map_nil,branch,
      List.cons_append,List.nil_append,zero] using cmp
  have select : ReduceTuple (s,f,[const32 0,branch])
      (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have empty : ReduceTrans (s,f,[.basic (.block (.result none) [])]) (s,f,[]) :=
    void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
  exact (cmp'.tail select).trans empty

def copyBoundCheck : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 2 |>.take 6)

theorem copy_bound_code_exact : copyBoundCheck =
    [.basic (.getLocal 3),.basic (.getLocal 1),.basic (.relop .i32 (.i (.lt .u))),
      const32 16,const32 0,.basic (.call 5)] := by decide +kernel

/-- The real index<base check and successful native require call, retaining code16/detail0. -/
theorem copy_bound_execution (s : StoreRecord) (f : Frame) (idx base : I32) (address : Nat)
    (saved : f.locs[3]? = some (.int32 idx)) (limit : f.locs[1]? = some (.int32 base))
    (room : idx.toNat < base.toNat) (binding : f.inst.funcs[5]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,copyBoundCheck) (s,f,[]) := by
  have cmp := reduceTrans_append (local_lt_execution s f 3 1 idx base saved limit)
    [const32 16,const32 0,.basic (.call 5)]
  have one : wasmBool (decide (idx.toNat < base.toNat)) = (1 : I32) := by
    simp only [room,decide_true]
    rfl
  have cmp' : ReduceTrans (s,f,copyBoundCheck)
      (s,f,[const32 1,const32 16,const32 0,.basic (.call 5)]) := by
    rw [copy_bound_code_exact]
    simpa only [List.cons_append,List.nil_append,one] using cmp
  exact cmp'.trans (require_call_execution s f f.inst address 1 16 0 binding closure (by decide))

/-- Original hit(24) and index guard form one mixed machine/host prefix. -/
theorem copy_recursive_guard (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (idx base : I32) (hitAddress requireAddress : Nat)
    (saved : f.locs[3]? = some (.int32 idx)) (limit : f.locs[1]? = some (.int32 base))
    (room : idx.toNat < base.toNat)
    (hitBinding : f.inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ∃ acts, BrowserRun b acts
      ⟨s,f,toEList (CopyBody.recurseCode.take 8),w⟩
      ⟨s,f,[],{w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w hitAddress 24 hitBinding hitClosure
  have hit' := browser_run_append hit copyBoundCheck
  obtain ⟨guardActs,guard,_⟩ := browser_run_of_reduceTrans
    (copy_bound_execution s f idx base requireAddress saved limit room requireBinding requireClosure)
    b {w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}
  have hit'' : BrowserRun b hitActs ⟨s,f,toEList (CopyBody.recurseCode.take 8),w⟩
      ⟨s,f,copyBoundCheck,{w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
    simpa only [appendBrowserConfig,copyBoundCheck,CopyBody.recurseCode,toEList,List.take,List.drop,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using hit'
  exact ⟨_,browser_run_trans hit'' guard⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.local_lt_execution
#print axioms SectorLisp.WasmBridge.copy_old_false
#print axioms SectorLisp.WasmBridge.copy_bound_code_exact
#print axioms SectorLisp.WasmBridge.copy_bound_execution
#print axioms SectorLisp.WasmBridge.copy_recursive_guard
