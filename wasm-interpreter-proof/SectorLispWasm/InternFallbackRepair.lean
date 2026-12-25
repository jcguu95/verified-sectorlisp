import SectorLispWasm.InitialSource
import SectorLispWasm.InternDynamic
import SectorLispWasm.InternSearch

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option cbv.maxSteps 5000000

namespace SectorLisp.WasmBridge.InternFallbackRepair
open Wasm

def namesEntry : Wasm.Expr := [.const (.int32 0),.setLocal 2]
def suffix : Wasm.Expr := namesEntry ++ InternBody.names ++ InternBody.newEntry ++
  InternBody.capacity ++ InternBody.copyEntry ++ InternBody.copyLoop ++ InternBody.finish
/-- Candidate repair: retain the fast twelve-name table, then search the whole
original NUL-delimited image and appended dynamic records from byte zero. -/
def body : Wasm.Expr := InternBody.cache ++ InternBody.builtins ++ suffix

def bytes : ByteArray := ⟨#[224,1,1,3,127,32,0,65,1,106,36,7,2,64,3,64,32,1,65,12,79,13,1,65,128,128,2,32,1,65,4,108,106,40,2,0,33,2,32,2,32,0,16,27,4,64,65,32,16,3,32,2,15,11,32,1,65,1,106,33,1,12,0,11,11,65,0,33,2,2,64,3,64,32,2,35,2,79,13,1,32,2,32,0,16,27,4,64,65,32,16,3,32,2,15,11,2,64,3,64,32,2,45,0,0,69,13,1,32,2,65,1,106,33,2,12,0,11,11,32,2,65,1,106,33,2,12,0,11,11,65,33,16,3,35,2,33,2,32,2,32,0,106,65,1,106,33,3,32,3,35,6,77,32,3,65,128,128,2,77,113,65,3,65,0,16,5,65,0,33,1,2,64,3,64,32,1,32,0,79,13,1,32,2,32,1,106,35,9,32,1,106,45,0,0,58,0,0,32,1,65,1,106,33,1,12,0,11,11,32,2,32,0,106,65,0,58,0,0,32,3,36,2,32,2,11]⟩

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

theorem decoded : Wasm.Binary.complete (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    bytes.toByteSlice = .ok (#[ (3,ValueType.i32) ],body) := by decide +kernel

/-- Original READ's non-ASCII pending byte can name an existing instruction-byte atom. -/
theorem original_pending_name : X86.firstInitialName [188] InitialBuiltins.originalRecords = some 55 := by decide_cbv

/-- The old twelve-name search misses that same source spelling. -/
theorem old_pending_name : X86.firstInitialName [188] InitialBuiltins.records = none := by decide_cbv

/-- ASCII input alone does not force ASCII pending: an interned 187-byte name
sets BP/cache188, and native31 masks that cache to the unchanged byte188. -/
theorem pending_after_long_name : BitVec.ofNat 8 ((List.replicate 187 (65 : X86.Byte)).length+1) = 188 := by decide_cbv

private theorem lookup_member {token : List X86.Byte} {rs : List (Nat × List X86.Byte)} {offset : Nat}
    (found : X86.firstInitialName token rs = some offset) : (offset,token) ∈ rs := by
  induction rs with
  | nil => simp [X86.firstInitialName] at found
  | cons entry rest ih =>
    rcases entry with ⟨symbol,name⟩
    by_cases same : name = token
    · subst name
      simp only [X86.firstInitialName,ite_true,Option.some.injEq] at found
      subst symbol
      exact List.mem_cons_self
    · simp only [X86.firstInitialName,ite_eq_right same] at found
      exact List.mem_cons_of_mem _ (ih found)

/-- Every fast-table spelling has its original first-match identity. -/
theorem builtin_coherence : ∀ j : Fin 12,
    let e := InitialBuiltins.records[j.val]'(by rw [InitialBuiltins.count]; exact j.isLt)
    X86.firstInitialName e.2 InitialBuiltins.originalRecords = some e.1 := by decide_cbv

/-- For ALL byte tokens and arbitrary dynamic records, front-loading the fast
builtin table preserves the original ordered whole-image lookup. No ASCII premise. -/
theorem full_lookup (token : List X86.Byte) (dynamic : List (Nat × List X86.Byte)) :
    X86.firstInitialName token (InitialBuiltins.records ++ (InitialBuiltins.originalRecords ++ dynamic)) =
      X86.firstInitialName token (InitialBuiltins.originalRecords ++ dynamic) := by
  rw [first_initial_name_append]
  cases hit : X86.firstInitialName token InitialBuiltins.records with
  | none => rfl
  | some offset =>
    obtain ⟨j,bound,entry⟩ := List.mem_iff_getElem.mp (lookup_member hit)
    have initial := builtin_coherence ⟨j,by rw [←InitialBuiltins.count]; exact bound⟩
    simp only [entry] at initial
    rw [first_initial_name_append,initial]

private theorem chain_stored (m : Memory) (start finish : Nat) (rs : List (Nat × List X86.Byte))
    (chain : X86.initialSymbolChain start rs finish = true)
    (physical : ∀ e ∈ rs, NameStored m e.1 e.2 ∧ NoNul e.2 ∧ e.1+e.2.length < 32768) :
    InternDynamicStored m start finish rs := by
  induction rs generalizing start with
  | nil =>
    simp only [X86.initialSymbolChain,beq_iff_eq] at chain
    subst finish
    exact .nil start
  | cons entry rest ih =>
    rcases entry with ⟨offset,name⟩
    simp only [X86.initialSymbolChain,Bool.and_eq_true,beq_iff_eq] at chain
    obtain ⟨same,tail⟩ := chain
    subst offset
    have head := physical (start,name) (List.mem_cons_self)
    exact .cons start finish name rest head.1 head.2.1 head.2.2
      (ih (start+name.length+1) tail (fun e h => physical e (List.mem_cons_of_mem _ h)))

theorem original_nonzero (symbol : X86.InitialSymbol) : NoNul (X86.initialSymbolName symbol) := by
  have finite : ∀ symbol : X86.InitialSymbol, ∀ i : Fin (X86.initialSymbolName symbol).length,
      (X86.initialSymbolName symbol)[i.val] ≠ 0 := by
    intro symbol
    cases symbol <;> decide_cbv
  intro i bound
  exact finite symbol ⟨i,bound⟩

/-- All original31 plus LAMBDA are stored as one complete NUL-delimited chain
starting at0, supplying the existing generic whole-record search invariant. -/
theorem full_names_stored : InternDynamicStored InitialData.memory 0 478 InitialBuiltins.originalRecords := by
  apply chain_stored
  · decide_cbv
  · intro e member
    simp only [InitialBuiltins.originalRecords,List.mem_append,List.mem_singleton] at member
    rcases member with original | lambda
    · obtain ⟨symbol,_,eq⟩ := List.mem_map.mp original
      subst e
      obtain ⟨_,_,bound⟩ := InitialBuiltins.original_layout symbol
      exact ⟨InitialBuiltins.original_names symbol,original_nonzero symbol,by change X86.initialSymbolOffset symbol + (X86.initialSymbolName symbol).length < 32768; omega⟩
    · subst e
      obtain ⟨stored,nonzero,bound⟩ := InitialBuiltins.names 11 471 [76,65,77,66,68,65] (by rfl)
      exact ⟨stored,nonzero,by change 471+6<32768; decide⟩

/- Actual repaired suffix entry, retaining all existing loop/control helpers. -/
theorem repaired_dynamic_entry (s : StoreRecord) (caller f : Frame) (locals : 2 < f.locs.length) :
    ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList suffix)]])
      (s,caller,internDynamicCode (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 0)))
        (toEList InternBody.nameBody)) := by
  let ready := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 0))
  have assign : ReduceTrans (s,f,toEList namesEntry) (s,ready,[]) := by
    have put : ReduceTuple (s,f,toEList namesEntry) (s,ready,[]) :=
      Reduce.setLocal rfl locals rfl
    exact .tail .refl put
  have first : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList suffix)]])
      (s,caller,[.local 1 ready [.label 1 [] (toEList (InternBody.names ++ internNewSuffix))]]) := by
    simpa only [ReduceTrans,ReduceTuple,suffix,internNewSuffix,toEList,List.map_append,List.append_assoc,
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

end SectorLisp.WasmBridge.InternFallbackRepair

#print axioms SectorLisp.WasmBridge.InternFallbackRepair.decoded
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.original_pending_name
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.old_pending_name
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.pending_after_long_name
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.builtin_coherence
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.full_lookup
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.original_nonzero
#print axioms SectorLisp.WasmBridge.InternFallbackRepair.full_names_stored

#print axioms SectorLisp.WasmBridge.InternFallbackRepair.repaired_dynamic_entry
