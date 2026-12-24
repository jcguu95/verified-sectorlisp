import SectorLispWasm.InternDynamicControl

namespace SectorLisp.WasmBridge
open Wasm

/-- Contiguous NUL-terminated dynamic records, independently of execution or a search result. -/
inductive InternDynamicStored (m : Memory) : Nat → Nat → List (Nat × List X86.Byte) → Prop
  | nil (offset : Nat) : InternDynamicStored m offset offset []
  | cons (offset finish : Nat) (name : List X86.Byte) (records : List (Nat × List X86.Byte))
      (stored : NameStored m offset name) (nonzero : NoNul name) (atom : offset+name.length < 32768)
      (tail : InternDynamicStored m (offset+name.length+1) finish records) :
      InternDynamicStored m offset finish ((offset,name)::records)

theorem InternDynamicStored.lower {m : Memory} {offset finish : Nat} {records : List (Nat × List X86.Byte)}
    (stored : InternDynamicStored m offset finish records) : offset≤finish := by
  induction stored with
  | nil => omega
  | cons offset finish name records stored nonzero atom tail ih => omega

/-- A matching dynamic conditional performs hit32 and the original four-label return. -/
theorem intern_dynamic_hit (b : HostBindings) (s : StoreRecord) (f caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch offset : Nat) (context : InternContext s inst m scratch)
    (instanceEq : f.inst = inst) (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,internDynamicCode f ([.basic (.block (.result none) InternBody.hitReturn)] ++ toEList (InternBody.nulLoop ++ InternBody.nameAdvance)),w⟩
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset)],hitWorld w 32⟩ := by
  let rest := toEList (InternBody.nulLoop ++ InternBody.nameAdvance)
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
  have nested := intern_dynamic_context (caller := caller) (browser_run_append (browser_run_label body 0 []) rest)
  have prefixRun := browser_run_trans (intern_dynamic_context (caller := caller) entryRun) nested
  have returned : ReduceTuple
      (s,caller,internDynamicCode f ([.label 0 [] [const32 (BitVec.ofNat 32 offset),.basic .return_]] ++ rest))
      (s,caller,[const32 (BitVec.ofNat 32 offset)]) := by
    simpa only [ReduceTuple] using intern_dynamic_return s caller f (BitVec.ofNat 32 offset) rest
  exact ⟨_,BrowserRun.tail prefixRun (.internal returned)⟩


def internDynamicResultCode (f : Frame) : Option Nat → List AdministrativeInstruction
  | some symbol => [const32 (BitVec.ofNat 32 symbol)]
  | none => [.local 1 f [.label 1 [] (toEList internNewSuffix)]]
def internDynamicResultWorld (w : HostWorld) : Option Nat → HostWorld
  | some _ => hitWorld w 32
  | none => w

/-- Complete dynamic first-match search, including every NUL walk and actual loop back edge. -/
theorem intern_dynamic_correct (b : HostBindings) (s : StoreRecord) (caller f : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch offset finish : Nat) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (frontier : Global)
    (context : InternContext s inst m scratch) (state : InternBuiltinState f inst token 12)
    (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (binding : inst.globs[2]? = some 2) (found : s.globals[2]? = some frontier)
    (value : frontier.val = .int32 (BitVec.ofNat 32 finish)) (finishBound : finish≤32768)
    (names : InternDynamicStored m offset finish records)
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ∃ actions finalFrame, BrowserRun b actions
      ⟨s,caller,internDynamicCode f (toEList InternBody.nameBody),w⟩
      ⟨s,caller,internDynamicResultCode finalFrame (X86.firstInitialName token records),
        internDynamicResultWorld w (X86.firstInitialName token records)⟩ ∧
      (X86.firstInitialName token records=none → InternBuiltinState finalFrame inst token 12 ∧
        finalFrame.locs[2]? = some (.int32 (BitVec.ofNat 32 finish))) := by
  induction names generalizing f with
  | nil finish =>
    obtain ⟨actions,run⟩ := intern_dynamic_finish b s caller f w finish frontier saved
      (by rw [state.instanceEq]; exact binding) found value (by omega)
    refine ⟨actions,f,?_,?_⟩
    · simpa only [X86.firstInitialName,internDynamicResultCode,internDynamicResultWorld] using run
    · intro _; exact ⟨state,saved⟩
  | cons offset finish name records nameStored nameNonzero nameAtom tail ih =>
    have before : offset < finish := by have lower := tail.lower; omega
    have test := intern_dynamic_test s f offset finish frontier saved
      (by rw [state.instanceEq]; exact binding) found value (by omega) (by omega)
    simp only [before,ite_true] at test
    have check := intern_name_check s f m scratch offset name token
      (by rw [state.instanceEq]; exact context) saved state.length nameStored tokenStored nameNonzero tokenNonzero
      nameAtom tokenBound tokenFits
    let rest := toEList (InternBody.nulLoop ++ InternBody.nameAdvance)
    have prefixRun : ReduceTrans (s,f,toEList InternBody.nameBody)
        (s,f,[.basic (.block (.result none) (if name=token then InternBody.hitReturn else []))] ++ rest) := by
      simpa only [ReduceTrans,ReduceTuple,InternBody.nameBody,toEList,List.map_append,List.append_assoc,List.nil_append,rest] using
        (reduceTrans_append test (toEList (InternBody.check ++ InternBody.nulLoop ++ InternBody.nameAdvance))).trans
          (reduceTrans_append check rest)
    by_cases same : name=token
    · have selected : ReduceTrans (s,f,toEList InternBody.nameBody)
          (s,f,[.basic (.block (.result none) InternBody.hitReturn)] ++ rest) := by
        simpa only [same,ite_true] using prefixRun
      obtain ⟨prefixActions,prefixBrowser,_⟩ := browser_run_of_reduceTrans selected b w
      obtain ⟨hitActions,hit⟩ := intern_dynamic_hit b s f caller inst m w scratch offset context state.instanceEq saved
      have run := browser_run_trans (intern_dynamic_context prefixBrowser) hit
      refine ⟨prefixActions ++ hitActions,f,?_,?_⟩
      · simpa only [X86.firstInitialName,same,ite_true,internDynamicResultCode,internDynamicResultWorld,rest] using run
      · intro impossible; simp only [X86.firstInitialName,same,ite_true] at impossible; contradiction
    · have selected : ReduceTrans (s,f,toEList InternBody.nameBody)
          (s,f,[.basic (.block (.result none) [])] ++ rest) := by
        simpa only [same,ite_false] using prefixRun
      have empty := void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
      have ready : ReduceTrans (s,f,toEList InternBody.nameBody) (s,f,rest) := by
        simpa only [ReduceTrans,ReduceTuple,List.nil_append] using selected.trans (reduceTrans_append empty rest)
      have nul := intern_nul_correct s f m offset name saved state.locals
        (by rw [state.instanceEq]; exact context.memoryBinding) context.memoryLookup nameStored
        ((no_nul_iff name).mp nameNonzero) nameAtom (by have page:=context.atomMemory; omega)
      let atNul := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (offset+name.length)))
      have nulSaved : atNul.locs[2]? = some (.int32 (BitVec.ofNat 32 (offset+name.length))) := by
        simpa only [atNul,setLocalFrame] using List.getElem?_set_self state.locals
      have advance := intern_name_advance s atNul (offset+name.length) nulSaved
        (by simpa [atNul,setLocalFrame] using state.locals)
      let next := setLocalFrame atNul 2 (.int32 (BitVec.ofNat 32 (offset+name.length+1)))
      have iteration : ReduceTrans (s,f,toEList InternBody.nameBody) (s,next,[.basic (.br 0)]) := by
        have afterNul := ready.trans (by
          simpa only [ReduceTrans,ReduceTuple,rest,toEList,List.map_append,List.nil_append,atNul] using
            reduceTrans_append nul (toEList InternBody.nameAdvance))
        exact afterNul.trans advance
      obtain ⟨iterationActions,iterationBrowser,_⟩ := browser_run_of_reduceTrans iteration b w
      obtain ⟨repeatActions,repeatBrowser⟩ := intern_dynamic_repeat (caller := caller) iterationBrowser
      have nextState : InternBuiltinState next inst token 12 := (state.afterOffset (offset := offset+name.length)).afterOffset
      have nextSaved : next.locs[2]? = some (.int32 (BitVec.ofNat 32 (offset+name.length+1))) := by
        simpa only [next,setLocalFrame] using List.getElem?_set_self (by simpa [atNul,setLocalFrame] using state.locals)
      obtain ⟨nextActions,finalFrame,child,post⟩ := ih next nextState nextSaved value finishBound
      have run := browser_run_trans repeatBrowser child
      refine ⟨repeatActions ++ nextActions,finalFrame,?_,?_⟩
      · simpa only [X86.firstInitialName,same,ite_false,internDynamicResultCode,internDynamicResultWorld] using run
      · intro missing; apply post; simpa only [X86.firstInitialName,same,ite_false] using missing

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.InternDynamicStored.lower
#print axioms SectorLisp.WasmBridge.intern_dynamic_hit
#print axioms SectorLisp.WasmBridge.intern_dynamic_correct
