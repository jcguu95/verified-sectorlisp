import SectorLispWasm.RepairedInternControl
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedIntern
open Wasm SlispCompiler.Wasm
def internBuiltinResultCode (f : Frame) : Option Nat → List AdministrativeInstruction
  | some symbol => [const32 (BitVec.ofNat 32 symbol)]
  | none => [.local 1 f [.label 1 [] (toEList InternFallbackRepair.suffix)]]
def internBuiltinResultWorld (w : HostWorld) : Option Nat → HostWorld
  | some _ => hitWorld w 32
  | none => w

/-- Complete actual builtin search against the original ordered firstInitialName specification.
Source-list induction supplies every iteration; both first-match and all-missing outcomes are proved. -/
theorem intern_builtin_correct (b : HostBindings) (s : StoreRecord) (caller f : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch i : Nat) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte))
    (context : InternContext s inst m scratch) (state : InternBuiltinState f inst token i)
    (names : InternNamesStored m i records) (count : i+records.length=12)
    (tokenStored : TokenStored m scratch token) (tokenNonzero : NoNul token)
    (tokenBound : token.length < 32768) (tokenFits : scratch+token.length < 4294967296) :
    ∃ actions finalFrame, BrowserRun b actions
      ⟨s,caller,internBuiltinCode f (toEList InternBody.builtinBody),w⟩
      ⟨s,caller,internBuiltinResultCode finalFrame (X86.firstInitialName token records),
        internBuiltinResultWorld w (X86.firstInitialName token records)⟩ ∧
      (X86.firstInitialName token records = none → InternBuiltinState finalFrame inst token 12) := by
  induction records generalizing i f with
  | nil =>
    have index : i=12 := by simpa using count
    have saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 12)) := by simpa only [index] using state.cursor
    obtain ⟨actions,run⟩ := intern_builtin_finish b s caller f w saved
    refine ⟨actions,f,?_,?_⟩
    · simpa only [X86.firstInitialName,internBuiltinResultCode,internBuiltinResultWorld] using run
    · intro _; simpa only [index] using state
  | cons record records ih =>
    rcases record with ⟨offset,name⟩
    have before : i < 12 := by simp only [List.length_cons] at count; omega
    have pointer : load32 (memoryView m.data) (32768+4*i) = BitVec.ofNat 32 offset := by
      simpa only [Nat.add_zero] using names.pointers 0 offset name (by simp)
    obtain ⟨nameStored,nameNonzero,nameAtom⟩ := names.names 0 offset name (by simp)
    let f2 := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))
    have state2 : InternBuiltinState f2 inst token i := state.afterOffset
    have headRun := intern_builtin_head s f inst m scratch i offset name token context state pointer nameStored tokenStored
      nameNonzero tokenNonzero nameAtom before tokenBound tokenFits
    by_cases same : name=token
    · have selected : ReduceTrans (s,f,toEList InternBody.builtinBody)
          (s,f2,[.basic (.block (.result none) InternBody.hitReturn)] ++ toEList InternBody.builtinAdvance) := by
        simpa only [same,ite_true,f2] using headRun
      obtain ⟨headActions,headBrowser,_⟩ := browser_run_of_reduceTrans selected b w
      have saved : f2.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
        simpa only [f2,setLocalFrame] using List.getElem?_set_self state.locals
      obtain ⟨hitActions,hit⟩ := intern_builtin_hit b s f2 caller inst m w scratch offset context state2.instanceEq saved
      have run := browser_run_trans (intern_builtin_context headBrowser) hit
      refine ⟨headActions ++ hitActions,f2,?_,?_⟩
      · simpa only [X86.firstInitialName,same,ite_true,internBuiltinResultCode,internBuiltinResultWorld] using run
      · intro impossible; simp only [X86.firstInitialName,same,ite_true] at impossible; contradiction
    · have selected : ReduceTrans (s,f,toEList InternBody.builtinBody)
          (s,f2,[.basic (.block (.result none) [])] ++ toEList InternBody.builtinAdvance) := by
        simpa only [same,ite_false,f2] using headRun
      have empty := void_block_execution (.refl : ReduceTrans (s,f2,toEList []) (s,f2,[]))
      have ready : ReduceTrans (s,f,toEList InternBody.builtinBody) (s,f2,toEList InternBody.builtinAdvance) := by
        simpa only [ReduceTrans,ReduceTuple,List.nil_append] using
          selected.trans (reduceTrans_append empty (toEList InternBody.builtinAdvance))
      let f3 := setLocalFrame f2 1 (.int32 (BitVec.ofNat 32 (i+1)))
      have advance := intern_builtin_advance s f2 i state2.cursor (by have h:=state2.locals; omega)
      have iteration : ReduceTrans (s,f,toEList InternBody.builtinBody) (s,f3,[.basic (.br 0)]) := ready.trans advance
      obtain ⟨iterationActions,iterationBrowser,_⟩ := browser_run_of_reduceTrans iteration b w
      obtain ⟨repeatActions,repeatBrowser⟩ := intern_builtin_repeat (caller := caller) iterationBrowser
      have state3 : InternBuiltinState f3 inst token (i+1) := state2.afterAdvance
      obtain ⟨nextActions,finalFrame,next,post⟩ := ih f3 (i+1) state3 names.tail
        (by simp only [List.length_cons] at count; omega)
      have run := browser_run_trans repeatBrowser next
      refine ⟨repeatActions ++ nextActions,finalFrame,?_,?_⟩
      · simpa only [X86.firstInitialName,same,ite_false] using run
      · intro missing; apply post
        simpa only [X86.firstInitialName,same,ite_false] using missing
end SectorLisp.WasmBridge.RepairedIntern
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_builtin_correct
