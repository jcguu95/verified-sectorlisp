import SectorLispWasm.AddrFailureBindings

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler SlispCompiler.Wasm
/-- The real saved index/global count guard reaches abort4 code4/index. -/
theorem addr_bound_failure (s : StoreRecord) (f : Frame) (index count : I32) (countAddress requireAddress : Nat)
    (saved : f.locs[1]? = some (.int32 index)) (globalBinding : f.inst.globs[1]? = some countAddress)
    (g : Global) (globalLookup : s.globals[countAddress]? = some g) (globalValue : g.val = .int32 count)
    (full : count.toNat≤index.toNat) (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortAddress : Nat) (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f (toEList addrBound) 4 index := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let rest : List AdministrativeInstruction := [const32 4,.basic (.getLocal 1),.basic (.call 5)]
  have read : ReduceTuple (s,f,toEList addrBound)
      (s,f,[const32 index,.basic (.getGlobal 1),cmp] ++ rest) :=
    reduce_append (Reduce.getLocal saved) ([.basic (.getGlobal 1),cmp] ++ rest)
  have globalStep : Reduce s f [.basic (.getGlobal 1)] s f [const32 count] := by
    simpa only [globalValue,const32] using global_read_step s f 1 countAddress g globalBinding globalLookup
  have counted : ReduceTuple (s,f,[const32 index,.basic (.getGlobal 1),cmp] ++ rest)
      (s,f,[const32 index,const32 count,cmp] ++ rest) :=
    reduce_context globalStep [const32 index] ([cmp] ++ rest : List AdministrativeInstruction) rfl
  have comparison : appRelop (.i (.lt .u)) (.int32 index) (.int32 count) = false := by
    change decide (index.toNat < count.toNat) = false
    simp only [show ¬index.toNat<count.toNat by omega,decide_false]
  have compare : ReduceTuple (s,f,[const32 index,const32 count,cmp] ++ rest)
      (s,f,[const32 0] ++ rest) := by
    have step : Reduce s f [const32 index,const32 count,cmp]
        s f [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 index) (.int32 count)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 index) (v2 := .int32 count)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    rw [comparison] at step
    exact reduce_append step rest
  have detail : ReduceTuple (s,f,[const32 0] ++ rest)
      (s,f,[const32 0,const32 4,const32 index,.basic (.call 5)]) :=
    reduce_context (Reduce.getLocal saved) [const32 0,const32 4] [.basic (.call 5)] rfl
  have args := (.tail (.tail (.tail (.tail .refl read) counted) compare) detail :
    ReduceTrans (s,f,toEList addrBound) (s,f,[const32 0,const32 4,const32 index,.basic (.call 5)]))
  obtain ⟨out,hole,path,pending⟩ := require_zero_abort_path s f f.inst 4 index requireAddress abortAddress
    requireBinding requireClosure abortBinding abortClosure
  exact ⟨out,hole,args.trans path,pending⟩

/-- Complete addr9 selects its cell branch, successfully executes decoder8,
saves the actual index, and rejects the full count. The address arithmetic and
all cell loads remain suspended, and the complete store is unchanged. -/
theorem addr_cell_count_body_failure (env : AddrFailureRuntime) (s : StoreRecord) (f : Frame) (index count : Nat)
    (g : Global) (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 (runtimeWord (.cell index)))) (locals : 1 < f.locs.length)
    (lookup : s.globals[env.countAddress]? = some g) (value : g.val = .int32 (BitVec.ofNat 32 count))
    (bound : 32768+4*index < 4294967296) (countFits : count < 4294967296) (full : count≤index) :
    ∃ out hole, ReduceTrans (s,f,toEList FieldBody.addr)
      (s,setLocalFrame f 1 (.int32 (BitVec.ofNat 32 index)),out) ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 4,.int32 (BitVec.ofNat 32 index)] hole) := by
  let p := runtimeWord (.cell index)
  let ready := setLocalFrame f 1 (.int32 (BitVec.ofNat 32 index))
  have check := addr_cell_check s f p saved (copy_cell_tag index bound)
  have decodeRun := decode_call_correct s f env.inst p env.decodeAddress env.requireAddress
    (.inr (source_cell_aligned index bound)) (by rw [instEq]; exact env.decodeBinding)
    (by rw [funcs]; exact env.decodeClosure) env.requireBinding (by rw [funcs]; exact env.requireClosure)
  have get : ReduceTuple (s,f,toEList [.getLocal 0,.call 8,.drop])
      (s,f,[const32 p,.basic (.call 8),.basic .drop]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 8),.basic .drop]
  have decoded := reduceTrans_append decodeRun [.basic .drop]
  have decodePrefix : ReduceTrans (s,f,toEList [.getLocal 0,.call 8,.drop]) (s,f,[]) :=
    ((show ReduceTrans (s,f,toEList [.getLocal 0,.call 8,.drop])
      (s,f,[const32 p,.basic (.call 8),.basic .drop]) from .tail .refl get).trans decoded).tail
      (.simple (.drop (v := .int32 p)))
  have indexValue : copyIndex p = BitVec.ofNat 32 index := by
    apply BitVec.eq_of_toNat_eq
    rw [copy_index_source index bound]
    simp only [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have indexed := addr_index_execution s f p saved locals
  rw [indexValue] at indexed
  have savedIndex : ready.locs[1]? = some (.int32 (BitVec.ofNat 32 index)) := by
    simpa only [ready,setLocalFrame] using List.getElem?_set_self locals
  have failed := (addr_bound_failure s ready (BitVec.ofNat 32 index) (BitVec.ofNat 32 count)
    env.countAddress env.requireAddress savedIndex (by rw [show ready.inst=env.inst from instEq];exact env.countBinding)
    g lookup value (by simp only [BitVec.toNat_ofNat];omega)
    (by rw [show ready.inst=env.inst from instEq];exact env.requireBinding)
    (by rw [funcs,show ready.inst=env.inst from instEq];exact env.requireClosure)
    env.abortAddress (by rw [show ready.inst=env.inst from instEq];exact env.abortBinding)
    (by rw [funcs];exact env.abortClosure)).append (toEList addrResult)
  obtain ⟨out,hole,path,pending⟩ := failed
  have first := reduceTrans_append check (toEList FieldBody.addrCell)
  have second := reduceTrans_append decodePrefix (toEList (addrIndex++addrBound++addrResult))
  have third := reduceTrans_append indexed (toEList (addrBound++addrResult))
  refine ⟨out,hole,?_,pending⟩
  simpa only [ReduceTrans,ReduceTuple,FieldBody.addr,addr_cell_exact,toEList,List.map_append,List.nil_append,List.append_assoc,ready]
    using ((first.trans second).trans third).trans path

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.addr_bound_failure
#print axioms SectorLisp.WasmBridge.addr_cell_count_body_failure
