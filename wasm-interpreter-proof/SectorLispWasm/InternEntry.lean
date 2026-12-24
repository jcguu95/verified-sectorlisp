import SectorLispWasm.InternBuiltin

namespace SectorLisp.WasmBridge
open Wasm

def internFrame (inst : Instance) (length : I32) : Frame :=
  {inst := inst,locs := [.int32 length,.int32 0,.int32 0,.int32 0]}

/-- Actual native intern28 entry, cache assignment, and original builtin block/loop labels. -/
theorem intern_native_entry (s : StoreRecord) (caller : Frame) (inst : Instance) (length : I32)
    (address : Nat) (cache : Global)
    (binding : caller.inst.funcs[28]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternBody.body))
    (cacheBinding : inst.globs[7]? = some 7) (cacheLookup : s.globals[7]? = some cache) :
    ReduceTrans (s,caller,[const32 length,.basic (.call 28)])
      (writeGlobal s 7 cache (.int32 (length+1)),caller,
        internBuiltinCode (internFrame inst length) (toEList InternBody.builtinBody)) := by
  let args : List Wasm.Value := [.int32 length]
  let entry : Frame := {inst := inst,locs := args ++ nZeros [.i32,.i32,.i32]}
  let s1 := writeGlobal s 7 cache (.int32 (length+1))
  have call : ReduceTuple (s,caller,[const32 length,.basic (.call 28)])
      (s,caller,[const32 length,.invoke address]) :=
    reduce_context (Reduce.call binding) [const32 length] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 length,.invoke address])
      (s,caller,[.local 1 entry [.label 1 [] (toEList InternBody.body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternBody.body)
      [.i32] [.i32,.i32,.i32] args 1 3 (nZeros [.i32,.i32,.i32]) inst closure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have cacheRun := intern_cache_execution s entry length cache (by simp [entry,args,nZeros]) cacheBinding cacheLookup
  have cacheWrapped : ReduceTrans (s,caller,[.local 1 entry [.label 1 [] (toEList InternBody.body)]])
      (s1,caller,[.local 1 entry [.label 1 [] (toEList (InternBody.builtins ++ InternBody.suffix))]]) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.body,toEList,List.map_append,List.append_assoc,List.nil_append,s1] using
      reduceTrans_native_context (reduceTrans_append cacheRun (toEList (InternBody.builtins ++ InternBody.suffix))) caller 1
  have openBlock : Reduce s1 entry [.basic (.block (.result none) [.loop (.result none) InternBody.builtinBody])]
      s1 entry [.label 0 [] [internBuiltinLoopInstruction]] :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have openLoop : Reduce s1 entry [internBuiltinLoopInstruction]
      s1 entry [internBuiltinLoopLabel (toEList InternBody.builtinBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have first : ReduceTuple (s1,caller,[.local 1 entry [.label 1 [] (toEList (InternBody.builtins ++ InternBody.suffix))]])
      (s1,caller,[.local 1 entry [.label 1 [] ([.label 0 [] [internBuiltinLoopInstruction]] ++ toEList InternBody.suffix)]]) := by
    simpa only [ReduceTuple,InternBody.builtins,toEList,List.map_append,List.map_cons,List.map_nil] using
      reduce_native_context (reduce_append openBlock (toEList InternBody.suffix)) caller 1
  have second : ReduceTuple
      (s1,caller,[.local 1 entry [.label 1 [] ([.label 0 [] [internBuiltinLoopInstruction]] ++ toEList InternBody.suffix)]])
      (s1,caller,internBuiltinCode entry (toEList InternBody.builtinBody)) := by
    simpa only [ReduceTuple,internBuiltinCode] using
      reduce_native_context (reduce_append (reduce_label_context openLoop 0) (toEList InternBody.suffix)) caller 1
  have enter : ReduceTrans (s,caller,[const32 length,.basic (.call 28)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList InternBody.body)]]) := .tail (.tail .refl call) invoke
  simpa only [ReduceTrans,ReduceTuple,s1,entry,args,nZeros,bitzero,Int.zero,internFrame,BitVec.ofNat_eq_ofNat,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append] using ((enter.trans cacheWrapped).tail first).tail second

/-- Full native call28 through builtin first-match return or exact dynamic-name continuation. -/
theorem intern_builtin_call (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch : Nat) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (address : Nat) (cache : Global)
    (context : InternContext s inst m scratch) (instanceEq : caller.inst = inst)
    (binding : inst.funcs[28]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternBody.body))
    (cacheBinding : inst.globs[7]? = some 7) (cacheLookup : s.globals[7]? = some cache)
    (names : InternNamesStored m 0 records) (count : records.length=12)
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ∃ actions finalFrame, BrowserRun b actions
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 28)],w⟩
      ⟨writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1)),caller,
        internBuiltinResultCode finalFrame (X86.firstInitialName token records),
        internBuiltinResultWorld w (X86.firstInitialName token records)⟩ ∧
      (X86.firstInitialName token records = none → InternBuiltinState finalFrame inst token 12) := by
  let s1 := writeGlobal s 7 cache (.int32 (BitVec.ofNat 32 token.length+1))
  have entry := intern_native_entry s caller inst (BitVec.ofNat 32 token.length) address cache
    (by rw [instanceEq]; exact binding) closure cacheBinding cacheLookup
  obtain ⟨entryActions,entryBrowser,_⟩ := browser_run_of_reduceTrans entry b w
  have state : InternBuiltinState (internFrame inst (BitVec.ofNat 32 token.length)) inst token 0 := by
    constructor <;> simp [internFrame]
  obtain ⟨searchActions,finalFrame,search,post⟩ := intern_builtin_correct b s1 caller
    (internFrame inst (BitVec.ofNat 32 token.length)) inst m w scratch 0 token records
    (context.afterCache cache (BitVec.ofNat 32 token.length)) state names (by simpa using count)
    tokenStored tokenNonzero tokenBound tokenFits
  exact ⟨_,finalFrame,browser_run_trans entryBrowser search,post⟩

/-- Within the original 16-bit source cache range, the native 32-bit cache is its exact extension. -/
theorem intern_cache_source_word (length : Nat) (bound : length+1 < 65536) :
    BitVec.ofNat 32 length+1 = BitVec.ofNat 32 (BitVec.ofNat 16 (length+1)).toNat := by
  have width : (BitVec.ofNat 16 (length+1)).toNat=length+1 := Nat.mod_eq_of_lt bound
  rw [width]
  change BitVec.ofNat 32 length + BitVec.ofNat 32 1 = _
  exact (BitVec.ofNat_add length 1).symm

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.intern_native_entry

#print axioms SectorLisp.WasmBridge.intern_builtin_call

#print axioms SectorLisp.WasmBridge.intern_cache_source_word
