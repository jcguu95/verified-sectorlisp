import SectorLispWasm.InternDynamic
import SectorLispWasm.InternEntry

namespace SectorLisp.WasmBridge
open Wasm

/-- Ordered concatenation searches the builtin table before all dynamic records. -/
theorem first_initial_name_append (token : List X86.Byte) (a c : List (Nat × List X86.Byte)) :
    X86.firstInitialName token (a++c) =
      match X86.firstInitialName token a with
      | some symbol => some symbol
      | none => X86.firstInitialName token c := by
  induction a with
  | nil => rfl
  | cons record records ih =>
    rcases record with ⟨offset,name⟩
    by_cases same : name=token <;> simp only [List.cons_append,X86.firstInitialName,same,ite_true,ite_false,ih]

/-- Actual assignment of offset478 and opening of both original dynamic-search labels. -/
theorem intern_dynamic_entry (s : StoreRecord) (caller f : Frame) (locals : 2 < f.locs.length) :
    ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList InternBody.suffix)]])
      (s,caller,internDynamicCode (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 478)))
        (toEList InternBody.nameBody)) := by
  let ready := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 478))
  have assign : ReduceTrans (s,f,toEList InternBody.namesEntry) (s,ready,[]) := by
    have put : ReduceTuple (s,f,toEList InternBody.namesEntry) (s,ready,[]) :=
      Reduce.setLocal rfl locals rfl
    exact .tail .refl put
  have first : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList InternBody.suffix)]])
      (s,caller,[.local 1 ready [.label 1 [] (toEList (InternBody.names ++ internNewSuffix))]]) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.suffix,internNewSuffix,toEList,List.map_append,List.append_assoc,
      List.nil_append] using
      reduceTrans_native_context (reduceTrans_append assign (toEList (InternBody.names ++ internNewSuffix))) caller 1
  have block : Reduce s ready [.basic (.block (.result none) [.loop (.result none) InternBody.nameBody])]
      s ready [.label 0 [] [internDynamicLoopInstruction]] :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have loop : Reduce s ready [internDynamicLoopInstruction] s ready [internDynamicLoopLabel (toEList InternBody.nameBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have enter : ReduceTuple (s,caller,[.local 1 ready [.label 1 [] (toEList (InternBody.names ++ internNewSuffix))]])
      (s,caller,[.local 1 ready [.label 1 [] ([.label 0 [] [internDynamicLoopInstruction]] ++ toEList internNewSuffix)]]) := by
    simpa only [ReduceTuple,InternBody.names,toEList,List.map_append,List.map_cons,List.map_nil] using
      reduce_native_context (reduce_append block (toEList internNewSuffix)) caller 1
  have openLoop : ReduceTuple
      (s,caller,[.local 1 ready [.label 1 [] ([.label 0 [] [internDynamicLoopInstruction]] ++ toEList internNewSuffix)]])
      (s,caller,internDynamicCode ready (toEList InternBody.nameBody)) := by
    simpa only [ReduceTuple,internDynamicCode] using reduce_native_context
      (reduce_append (reduce_label_context loop 0) (toEList internNewSuffix)) caller 1
  exact (first.tail enter).tail openLoop

/-- Complete existing-name lookup from actual call28, through both ordered searches.
All misses reach the exact new-name code; allocation/copy is not claimed here. -/
theorem intern_search_call (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch finish : Nat) (token : List X86.Byte)
    (builtins dynamic : List (Nat × List X86.Byte)) (address : Nat) (cache frontier : Global)
    (context : InternContext s inst m scratch) (instanceEq : caller.inst = inst)
    (binding : inst.funcs[28]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternBody.body))
    (cacheBinding : inst.globs[7]? = some 7) (cacheLookup : s.globals[7]? = some cache)
    (frontierBinding : inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (frontierValue : frontier.val = .int32 (BitVec.ofNat 32 finish)) (finishBound : finish≤32768)
    (builtinNames : InternNamesStored m 0 builtins) (count : builtins.length=12)
    (dynamicNames : InternDynamicStored m 478 finish dynamic)
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ∃ actions finalFrame, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,
        internDynamicResultCode finalFrame (X86.firstInitialName token (builtins++dynamic)),
        internDynamicResultWorld w (X86.firstInitialName token (builtins++dynamic))⟩ ∧
      (X86.firstInitialName token (builtins++dynamic)=none → InternBuiltinState finalFrame inst token 12 ∧
        finalFrame.locs[2]? = some (.int32 (BitVec.ofNat 32 finish))) := by
  let s1 := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  obtain ⟨builtinActions,builtinFrame,builtinRun,builtinPost⟩ := intern_builtin_call b s caller inst m w scratch token
    builtins address cache context instanceEq binding closure cacheBinding cacheLookup builtinNames count
    tokenStored tokenNonzero tokenBound tokenFits
  cases lookup : X86.firstInitialName token builtins with
  | some symbol =>
    refine ⟨builtinActions,builtinFrame,?_,?_⟩
    · simpa only [first_initial_name_append,lookup,internBuiltinResultCode,internBuiltinResultWorld,
        internDynamicResultCode,internDynamicResultWorld] using builtinRun
    · intro impossible; simp only [first_initial_name_append,lookup] at impossible; contradiction
  | none =>
    have state := builtinPost lookup
    have entry := intern_dynamic_entry s1 caller builtinFrame state.locals
    obtain ⟨entryActions,entryRun,_⟩ := browser_run_of_reduceTrans entry b w
    let ready := setLocalFrame builtinFrame 2 (.int32 (BitVec.ofNat 32 478))
    have readyState : InternBuiltinState ready inst token 12 := state.afterOffset
    have readySaved : ready.locs[2]? = some (.int32 (BitVec.ofNat 32 478)) := by
      simpa only [ready,setLocalFrame] using List.getElem?_set_self state.locals
    have frontierRetained : s1.globals[2]? = some frontier := by
      rw [global_write_other _ 7 2 _ _ (by decide)]; exact frontierLookup
    obtain ⟨searchActions,finalFrame,search,post⟩ := intern_dynamic_correct b s1 caller ready inst m w scratch 478 finish
      token dynamic frontier (context.afterCache cache (BitVec.ofNat 32 token.length)) readyState readySaved
      frontierBinding frontierRetained frontierValue finishBound dynamicNames tokenStored tokenNonzero tokenBound tokenFits
    have builtinRun' : BrowserRun b builtinActions
        ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
        ⟨s1,caller,[.local 1 builtinFrame [.label 1 [] (toEList InternBody.suffix)]],w⟩ := by
      simpa only [lookup,internBuiltinResultCode,internBuiltinResultWorld,s1] using builtinRun
    have run := browser_run_trans (browser_run_trans builtinRun' entryRun) search
    refine ⟨(builtinActions ++ entryActions) ++ searchActions,finalFrame,?_,?_⟩
    · simpa only [first_initial_name_append,lookup,s1] using run
    · intro missing; apply post; simpa only [first_initial_name_append,lookup] using missing

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.first_initial_name_append
#print axioms SectorLisp.WasmBridge.intern_dynamic_entry
#print axioms SectorLisp.WasmBridge.intern_search_call
