import SectorLispWasm.InternControl
import SectorLisp.X86.InitialSymbols

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- An ordered source-name suffix represented by the actual four-byte builtin pointer table. -/
structure InternNamesStored (m : Memory) (start : Nat) (records : List (Nat × List X86.Byte)) : Prop where
  pointers : ∀ (j offset : Nat) (name : List X86.Byte), records[j]? = some (offset,name) →
    load32 (memoryView m.data) (32768+4*(start+j)) = BitVec.ofNat 32 offset
  names : ∀ (j offset : Nat) (name : List X86.Byte), records[j]? = some (offset,name) →
    NameStored m offset name ∧ NoNul name ∧ offset+name.length < 32768

/-- Removing the first source record advances the real pointer-table index by one. -/
theorem InternNamesStored.tail {m : Memory} {i offset : Nat} {name : List X86.Byte}
    {records : List (Nat × List X86.Byte)} (stored : InternNamesStored m i ((offset,name)::records)) :
    InternNamesStored m (i+1) records := by
  refine ⟨?_,?_⟩
  · intro j p candidate found
    have next := stored.pointers (j+1) p candidate (by simpa using found)
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using next
  · intro j p candidate found
    exact stored.names (j+1) p candidate (by simpa using found)

/-- Locals needed uniformly by the real search and its next source-induction step. -/
structure InternBuiltinState (f : Frame) (inst : Instance) (token : List X86.Byte) (i : Nat) : Prop where
  instanceEq : f.inst = inst
  length : f.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length))
  cursor : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i))
  fullLocals : 3 < f.locs.length

/-- The native intern frame retains its end local as well as all search locals. -/
theorem InternBuiltinState.locals {f : Frame} {inst : Instance} {token : List X86.Byte} {i : Nat}
    (state : InternBuiltinState f inst token i) : 2 < f.locs.length := by
  have bound := state.fullLocals; omega

/-- The real table load changes only the saved spelling offset. -/
theorem InternBuiltinState.afterOffset {f : Frame} {inst : Instance} {token : List X86.Byte} {i offset : Nat}
    (state : InternBuiltinState f inst token i) :
    InternBuiltinState (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))) inst token i := by
  refine ⟨state.instanceEq,?_,?_,?_⟩
  · simpa only [setLocalFrame_other _ 2 0 _ (by decide)] using state.length
  · simpa only [setLocalFrame_other _ 2 1 _ (by decide)] using state.cursor
  · simpa [setLocalFrame] using state.fullLocals

/-- The real back-edge assignment advances exactly one entry. -/
theorem InternBuiltinState.afterAdvance {f : Frame} {inst : Instance} {token : List X86.Byte} {i : Nat}
    (state : InternBuiltinState f inst token i) :
    InternBuiltinState (setLocalFrame f 1 (.int32 (BitVec.ofNat 32 (i+1)))) inst token (i+1) := by
  refine ⟨state.instanceEq,?_,?_,?_⟩
  · simpa only [setLocalFrame_other _ 1 0 _ (by decide)] using state.length
  · simpa only [setLocalFrame] using List.getElem?_set_self (by have h:=state.locals; omega : 1 < f.locs.length)
  · simpa [setLocalFrame] using state.fullLocals

/-- One complete original search prefix: bound, real pointer load, native eq_token, and if selection. -/
theorem intern_builtin_head (s : StoreRecord) (f : Frame) (inst : Instance) (m : Memory)
    (scratch i offset : Nat) (name token : List X86.Byte)
    (context : InternContext s inst m scratch) (state : InternBuiltinState f inst token i)
    (pointer : load32 (memoryView m.data) (32768+4*i) = BitVec.ofNat 32 offset)
    (nameStored : NameStored m offset name) (tokenStored : TokenStored m scratch token)
    (nameNonzero : NoNul name) (tokenNonzero : NoNul token) (nameAtom : offset+name.length < 32768)
    (before : i < 12) (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ReduceTrans (s,f,toEList InternBody.builtinBody)
      (s,setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset)),
        [.basic (.block (.result none) (if name=token then InternBody.hitReturn else []))] ++ toEList InternBody.builtinAdvance) := by
  let f2 := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))
  have state2 : InternBuiltinState f2 inst token i := state.afterOffset
  have test := intern_builtin_continue s f i state.cursor before
  have load := intern_builtin_address s f m i state.cursor state.locals
    (by rw [state.instanceEq]; exact context.memoryBinding) context.memoryLookup before context.atomMemory
  rw [pointer] at load
  have loaded : ReduceTrans (s,f,toEList InternBody.builtinBody)
      (s,f2,toEList (InternBody.check ++ InternBody.builtinAdvance)) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.builtinBody,toEList,List.map_append,List.append_assoc,List.nil_append,f2] using
      (reduceTrans_append test (toEList (InternBody.builtinAddress ++ InternBody.check ++ InternBody.builtinAdvance))).trans
        (reduceTrans_append load (toEList (InternBody.check ++ InternBody.builtinAdvance)))
  have savedOffset : f2.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
    simpa only [f2,setLocalFrame] using List.getElem?_set_self state.locals
  have check := intern_name_check s f2 m scratch offset name token
    (by rw [state2.instanceEq]; exact context) savedOffset state2.length nameStored tokenStored nameNonzero tokenNonzero
    nameAtom tokenBound tokenFits
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,f2] using
    loaded.trans (reduceTrans_append check (toEList InternBody.builtinAdvance))

/-- A matching actual conditional executes hit32 and prepares its native early return. -/
theorem intern_builtin_hit (b : HostBindings) (s : StoreRecord) (f caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch offset : Nat) (context : InternContext s inst m scratch)
    (instanceEq : f.inst = inst) (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,internBuiltinCode f ([.basic (.block (.result none) InternBody.hitReturn)] ++ toEList InternBody.builtinAdvance),w⟩
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset)],hitWorld w 32⟩ := by
  let rest := toEList InternBody.builtinAdvance
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) InternBody.hitReturn)] ++ rest)
      (s,f,[.label 0 [] (toEList InternBody.hitReturn)] ++ rest) :=
    reduce_append (Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl) rest
  obtain ⟨entryActs,entryRun,_⟩ := browser_run_of_reduceTrans
    (.tail .refl enter : ReduceTrans _ _) b w
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w context.hitAddress 32
    (by rw [instanceEq]; exact context.hitBinding) context.hitClosure
  have read : ReduceTuple (s,f,[.basic (.getLocal 2),.basic .return_])
      (s,f,[const32 (BitVec.ofNat 32 offset),.basic .return_]) :=
    reduce_append (Reduce.getLocal saved) [.basic .return_]
  obtain ⟨readActs,readRun,_⟩ := browser_run_of_reduceTrans (.tail .refl read : ReduceTrans _ _) b (hitWorld w 32)
  have body : BrowserRun b (hitActs ++ readActs) ⟨s,f,toEList InternBody.hitReturn,w⟩
      ⟨s,f,[const32 (BitVec.ofNat 32 offset),.basic .return_],hitWorld w 32⟩ := by
    simpa only [InternBody.hitReturn,toEList,List.map_cons,List.map_nil,appendBrowserConfig,List.cons_append,List.nil_append,const32] using
      browser_run_trans (browser_run_append hit [.basic (.getLocal 2),.basic .return_]) readRun
  have nested := intern_builtin_context (caller := caller) (browser_run_append (browser_run_label body 0 []) rest)
  have prefixRun := browser_run_trans (intern_builtin_context (caller := caller) entryRun) nested
  have returned : ReduceTuple
      (s,caller,internBuiltinCode f ([.label 0 [] [const32 (BitVec.ofNat 32 offset),.basic .return_]] ++ rest))
      (s,caller,[const32 (BitVec.ofNat 32 offset)]) := by
    simpa only [ReduceTuple] using intern_builtin_return s caller f (BitVec.ofNat 32 offset) rest
  exact ⟨_,BrowserRun.tail prefixRun (.internal returned)⟩

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.InternNamesStored.tail

#print axioms SectorLisp.WasmBridge.InternBuiltinState.afterOffset

#print axioms SectorLisp.WasmBridge.InternBuiltinState.afterAdvance

#print axioms SectorLisp.WasmBridge.intern_builtin_head

#print axioms SectorLisp.WasmBridge.intern_builtin_hit

#print axioms SectorLisp.WasmBridge.InternBuiltinState.locals
