import SectorLispWasm.EqTokenCursor
import SectorLispWasm.Control

namespace SectorLisp.WasmBridge
open Wasm

/-- Finite suffix comparison used as the specification of the native byte loop. -/
def eqTokenCompare (m : Memory) (offset scratch i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (memoryView m.data (offset+i) = memoryView m.data (scratch+i)) &&
      eqTokenCompare m offset scratch (i+1) n

def eqTokenLoopInstruction : AdministrativeInstruction := .basic (.loop (.result none) EqTokenBody.loopBody)
def eqTokenLoopLabel (code : List AdministrativeInstruction) : AdministrativeInstruction :=
  .label 0 [eqTokenLoopInstruction] code

def eqTokenLoopCode (f : Frame) (code : List AdministrativeInstruction) : List AdministrativeInstruction :=
  [.local 1 f [.label 1 [] [.label 0 [] [eqTokenLoopLabel code],const32 1]]]

/-- Lift an actual inner execution into its loop continuation. -/
theorem eq_token_loop_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (run : ReduceTrans (s,f,es) (s',f',es')) :
    ReduceTrans (s,f,[eqTokenLoopLabel es]) (s',f',[eqTokenLoopLabel es']) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,[eqTokenLoopLabel u.2.2])
        (v.1,v.2.1,[eqTokenLoopLabel v.2.2]) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | @tail u v huv step ih =>
      rcases u with ⟨su,fu,eu⟩
      rcases v with ⟨sv,fv,ev⟩
      have nested : ReduceTuple (su,fu,[eqTokenLoopLabel eu]) (sv,fv,[eqTokenLoopLabel ev]) :=
        Reduce.label eu ev 1 (.rec_ [] 0 [eqTokenLoopInstruction] (.base [] []) []) step
          (by simp [eqTokenLoopLabel,lfilled,lfill,constList]) (by simp [eqTokenLoopLabel,lfilled,lfill,constList])
      exact .tail ih nested
  exact lift run

/-- Every internal step remains inside the original caller and function labels. -/
theorem eq_token_caller_context {s s' : StoreRecord} {f f' : Frame} (caller : Frame)
    {es es' : List AdministrativeInstruction} (run : ReduceTrans (s,f,es) (s',f',es')) :
    ReduceTrans (s,caller,eqTokenLoopCode f es) (s',caller,eqTokenLoopCode f' es') := by
  exact reduceTrans_native_context
    (reduceTrans_append (reduceTrans_label_context (eq_token_loop_context run) 0) [const32 1]) caller 1

/-- Branch zero reopens the exact same comparison loop. -/
theorem eq_token_loop_repeat {s s' : StoreRecord} {f f' : Frame} (caller : Frame)
    (run : ReduceTrans (s,f,toEList EqTokenBody.loopBody) (s',f',[.basic (.br 0)])) :
    ReduceTrans (s,caller,eqTokenLoopCode f (toEList EqTokenBody.loopBody))
      (s',caller,eqTokenLoopCode f' (toEList EqTokenBody.loopBody)) := by
  have branch : ReduceTuple (s',f',[eqTokenLoopLabel [.basic (.br 0)]])
      (s',f',[eqTokenLoopInstruction]) := by
    exact .simple (.br (vs := []) (n := 0) (es := [eqTokenLoopInstruction]) 0 (.base [] []) rfl rfl
      (by simp [lfilled,lfill,constList]))
  have reopen : ReduceTuple (s',f',[eqTokenLoopInstruction])
      (s',f',[eqTokenLoopLabel (toEList EqTokenBody.loopBody)]) :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have loopRun := ((eq_token_loop_context run).tail branch).tail reopen
  exact reduceTrans_native_context
    (reduceTrans_append (reduceTrans_label_context loopRun 0) [const32 1]) caller 1

/-- At the last cursor, branch one exits both loop labels and returns one to the caller. -/
theorem eq_token_loop_finish (s : StoreRecord) (caller f : Frame) (count : Nat)
    (cursor : f.locs[2]? = some (.int32 (BitVec.ofNat 32 count)))
    (length : f.locs[1]? = some (.int32 (BitVec.ofNat 32 count))) :
    ReduceTrans (s,caller,eqTokenLoopCode f (toEList EqTokenBody.loopBody)) (s,caller,[const32 1]) := by
  let rest := toEList (EqTokenBody.different ++ EqTokenBody.advance)
  have test : ReduceTrans (s,f,toEList EqTokenBody.loopBody) (s,f,[.basic (.br 1)] ++ rest) := by
    simpa only [EqTokenBody.loopBody,toEList,List.map_append,List.append_assoc,rest] using
      reduceTrans_append (eq_token_test_finish s f count cursor length) rest
  have nested := eq_token_caller_context caller test
  have leave : Reduce s f [.label 0 [] [eqTokenLoopLabel ([.basic (.br 1)] ++ rest)]] s f [] := by
    exact .simple (.br (vs := []) (n := 0) (es := []) 1
      (.rec_ [] 0 [eqTokenLoopInstruction] (.base [] rest) []) rfl rfl
      (by simp [eqTokenLoopLabel,lfilled,lfill,constList]))
  have leaveWrapped : ReduceTuple (s,caller,eqTokenLoopCode f ([.basic (.br 1)] ++ rest))
      (s,caller,[.local 1 f [.label 1 [] [const32 1]]]) := by
    simpa only [ReduceTuple,eqTokenLoopCode,List.cons_append,List.nil_append] using
      reduce_native_context (reduce_append leave [const32 1]) caller 1
  have closeLabel : ReduceTuple (s,caller, [.local 1 f [.label 1 [] [const32 1]]])
      (s,caller,[.local 1 f [const32 1]]) := Reduce.local (.simple (.labelConst rfl))
  have closeFrame : ReduceTuple (s,caller,[.local 1 f [const32 1]]) (s,caller,[const32 1]) :=
    .simple (.localConst rfl rfl)
  exact ((nested.tail leaveWrapped).tail closeLabel).tail closeFrame

/-- Unequal bytes unwind the original if, loop, block and function labels. -/
theorem eq_token_loop_mismatch (s : StoreRecord) (caller f : Frame)
    (rest : List AdministrativeInstruction) :
    Reduce s caller (eqTokenLoopCode f ([.label 0 [] [const32 0,.basic .return_]] ++ rest))
      s caller [const32 0] := by
  exact .simple (ReduceSimple.return_ 4
    (.rec_ [] 1 [] (.rec_ [] 0 [] (.rec_ [] 0 [eqTokenLoopInstruction]
      (.rec_ [] 0 [] (.base [] []) rest) []) [const32 1]) [])
    (by simp [constList,isConst,const32]) rfl
    (by simp [eqTokenLoopCode,eqTokenLoopLabel,lfilled,lfill,constList,const32]))

/-- Natural-address bounds identify each actual wrapped i32 sum with its unwrapped address. -/
theorem eq_token_sum_nat (base i : Nat) (fits : base+i < 4294967296) :
    (BitVec.ofNat 32 base + BitVec.ofNat 32 i).toNat = base+i := by
  rw [← BitVec.ofNat_add]
  exact Nat.mod_eq_of_lt fits

/-- Complete finite native comparison loop, including the first mismatch and every recursive iteration.
No child execution is assumed; induction on the remaining bytes constructs it. -/
theorem eq_token_loop_correct (s : StoreRecord) (caller f : Frame) (m : Memory)
    (offset scratch i remaining : Nat) (address : Nat) (global : Global)
    (savedOffset : f.locs[0]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedI : f.locs[2]? = some (.int32 (BitVec.ofNat 32 i)))
    (savedLength : f.locs[1]? = some (.int32 (BitVec.ofNat 32 (i+remaining))))
    (locals : 2 < f.locs.length)
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (nameFits : offset+i+remaining < 4294967296) (tokenFits : scratch+i+remaining < 4294967296)
    (nameRoom : offset+i+remaining ≤ lengthMem m) (tokenRoom : scratch+i+remaining ≤ lengthMem m) :
    ReduceTrans (s,caller,eqTokenLoopCode f (toEList EqTokenBody.loopBody))
      (s,caller,[const32 (wasmBool (eqTokenCompare m offset scratch i remaining))]) := by
  induction remaining generalizing f i with
  | zero =>
    simpa [Nat.add_zero,eqTokenCompare,wasmBool,Int.one,BitVec.ofNat_eq_ofNat] using eq_token_loop_finish s caller f i savedI savedLength
  | succ remaining ih =>
    have nameSum := eq_token_sum_nat offset i (by omega)
    have tokenSum := eq_token_sum_nat scratch i (by omega)
    have test := eq_token_test_continue s f i (i+(remaining+1)) savedI savedLength (by omega) (by omega) (by omega)
    have different := eq_token_different s f m (BitVec.ofNat 32 offset) (BitVec.ofNat 32 scratch)
      (BitVec.ofNat 32 i) address global savedOffset savedI binding found value memoryBinding memoryFound
      (by rw [nameSum]; omega) (by rw [tokenSum]; omega)
    have selected : ReduceTrans (s,f,toEList EqTokenBody.loopBody)
        (s,f,[.basic (.block (.result none)
          (if memoryView m.data (offset+i) = memoryView m.data (scratch+i) then [] else EqTokenBody.no))]
            ++ toEList EqTokenBody.advance) := by
      simpa only [ReduceTrans,ReduceTuple,EqTokenBody.loopBody,toEList,List.map_append,List.append_assoc,
        List.nil_append,nameSum,tokenSum] using
        (reduceTrans_append test (toEList (EqTokenBody.different ++ EqTokenBody.advance))).trans
          (reduceTrans_append different (toEList EqTokenBody.advance))
    by_cases same : memoryView m.data (offset+i) = memoryView m.data (scratch+i)
    · have empty := void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
      have selectedSame : ReduceTrans (s,f,toEList EqTokenBody.loopBody)
          (s,f,[.basic (.block (.result none) [])] ++ toEList EqTokenBody.advance) := by
        simpa only [same,ite_true] using selected
      have selected' : ReduceTrans (s,f,toEList EqTokenBody.loopBody)
          (s,f,toEList EqTokenBody.advance) := by
        simpa only [ReduceTrans,ReduceTuple,List.nil_append] using
          selectedSame.trans (reduceTrans_append empty (toEList EqTokenBody.advance))
      let f' := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 (i+1)))
      have advanced := eq_token_advance_execution s f i savedI locals
      have iteration : ReduceTrans (s,f,toEList EqTokenBody.loopBody) (s,f',[.basic (.br 0)]) := selected'.trans advanced
      have offset' : f'.locs[0]? = some (.int32 (BitVec.ofNat 32 offset)) := by
        simpa only [f',setLocalFrame_other _ 2 0 _ (by decide)] using savedOffset
      have cursor' : f'.locs[2]? = some (.int32 (BitVec.ofNat 32 (i+1))) := by
        simpa only [f',setLocalFrame] using List.getElem?_set_self locals
      have length' : f'.locs[1]? = some (.int32 (BitVec.ofNat 32 ((i+1)+remaining))) := by
        simpa only [f',setLocalFrame_other _ 2 1 _ (by decide),Nat.add_assoc,Nat.add_comm remaining 1] using savedLength
      have next := ih f' (i+1) offset' cursor' length' (by simpa [f',setLocalFrame] using locals)
        binding memoryBinding (by omega) (by omega) (by omega) (by omega)
      simpa only [ReduceTrans,ReduceTuple,eqTokenCompare,same,decide_true,Bool.true_and] using
        (eq_token_loop_repeat caller iteration).trans next
    · have enter : Reduce s f [.basic (.block (.result none) EqTokenBody.no)]
          s f [.label 0 [] (toEList EqTokenBody.no)] :=
        Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
      have selectedDifferent : ReduceTrans (s,f,toEList EqTokenBody.loopBody)
          (s,f,[.basic (.block (.result none) EqTokenBody.no)] ++ toEList EqTokenBody.advance) := by
        simpa only [same,ite_false] using selected
      have enterStep : ReduceTuple
          (s,f,[.basic (.block (.result none) EqTokenBody.no)] ++ toEList EqTokenBody.advance)
          (s,f,[.label 0 [] (toEList EqTokenBody.no)] ++ toEList EqTokenBody.advance) := by
        simpa only [ReduceTuple] using reduce_append enter (toEList EqTokenBody.advance)
      have entered : ReduceTrans (s,f,toEList EqTokenBody.loopBody)
          (s,f,[.label 0 [] [const32 0,.basic .return_]] ++ toEList EqTokenBody.advance) := by
        simpa only [ReduceTrans,ReduceTuple,same,ite_false,EqTokenBody.no,toEList,List.map_cons,List.map_nil,const32] using
          selectedDifferent.tail enterStep
      have returnStep : ReduceTuple (s,caller,eqTokenLoopCode f
          ([.label 0 [] [const32 0,.basic .return_]] ++ toEList EqTokenBody.advance))
          (s,caller,[const32 0]) := by
        simpa only [ReduceTuple] using eq_token_loop_mismatch s caller f (toEList EqTokenBody.advance)
      have returned := (eq_token_caller_context caller entered).tail returnStep
      simpa [ReduceTrans,ReduceTuple,eqTokenCompare,same,wasmBool,Int.zero,BitVec.ofNat_eq_ofNat] using returned

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.eq_token_loop_context

#print axioms SectorLisp.WasmBridge.eq_token_caller_context

#print axioms SectorLisp.WasmBridge.eq_token_loop_repeat

#print axioms SectorLisp.WasmBridge.eq_token_loop_finish

#print axioms SectorLisp.WasmBridge.eq_token_loop_mismatch

#print axioms SectorLisp.WasmBridge.eq_token_sum_nat

#print axioms SectorLisp.WasmBridge.eq_token_loop_correct
