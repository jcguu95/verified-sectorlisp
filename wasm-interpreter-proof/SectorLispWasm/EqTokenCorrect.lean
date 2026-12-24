import SectorLispWasm.EqTokenGuard

namespace SectorLisp.WasmBridge
open Wasm

/-- The precise decision made by the shipped function: atom-space bound, NUL, then byte equality. -/
def eqTokenResult (m : Memory) (offset scratch length : Nat) : Bool :=
  if offset+length < 32768 then
    if memoryView m.data (offset+length) = 0 then eqTokenCompare m offset scratch 0 length else false
  else false

/-- Complete native function-frame execution, including both early guards and the full byte loop. -/
theorem eq_token_body_correct (s : StoreRecord) (caller f : Frame) (m : Memory)
    (offset scratch length : Nat) (address : Nat) (global : Global)
    (savedOffset : f.locs[0]? = some (.int32 (BitVec.ofNat 32 offset)))
    (savedLength : f.locs[1]? = some (.int32 (BitVec.ofNat 32 length)))
    (savedI : f.locs[2]? = some (.int32 0)) (locals : 2 < f.locs.length)
    (binding : f.inst.globs[9]? = some address) (found : s.globals[address]? = some global)
    (value : global.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (nameFits : offset+length < 4294967296) (tokenFits : scratch+length < 4294967296)
    (nameRoom : offset+length+1 ≤ lengthMem m) (tokenRoom : scratch+length ≤ lengthMem m) :
    ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList EqTokenBody.body)]])
      (s,caller,[const32 (wasmBool (eqTokenResult m offset scratch length))]) := by
  have nameSum := eq_token_sum_nat offset length nameFits
  let rest := toEList (EqTokenBody.nulCheck ++ EqTokenBody.compareLoop ++ [.const (.int32 1)])
  have bound := eq_token_bound_selection s f (BitVec.ofNat 32 offset) (BitVec.ofNat 32 length) savedOffset savedLength
  have selected : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList EqTokenBody.body)]])
      (s,caller,[.local 1 f [.label 1 []
        ([.basic (.block (.result none) (if offset+length < 32768 then [] else EqTokenBody.no))] ++ rest)]]) := by
    simpa only [ReduceTrans,ReduceTuple,EqTokenBody.body,toEList,List.map_append,List.append_assoc,nameSum,rest] using
      reduceTrans_native_context (reduceTrans_append bound rest) caller 1
  have empty := void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
  by_cases atom : offset+length < 32768
  · simp only [atom,ite_true] at selected
    have emptyWrapped := reduceTrans_native_context (reduceTrans_append empty rest) caller 1
    have checked : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList EqTokenBody.body)]])
        (s,caller,[.local 1 f [.label 1 [] rest]]) := by
      simpa only [ReduceTrans,ReduceTuple,atom,ite_true,List.nil_append] using
        selected.trans emptyWrapped
    let tailCode := toEList (EqTokenBody.compareLoop ++ [.const (.int32 1)])
    have nul := eq_token_nul_selection s f m (BitVec.ofNat 32 offset) (BitVec.ofNat 32 length)
      savedOffset savedLength memoryBinding memoryFound (by rw [nameSum]; exact nameRoom)
    have nulSelected : ReduceTrans (s,caller,[.local 1 f [.label 1 [] rest]])
        (s,caller,[.local 1 f [.label 1 []
          ([.basic (.block (.result none) (if memoryView m.data (offset+length) = 0 then [] else EqTokenBody.no))] ++ tailCode)]]) := by
      simpa only [ReduceTrans,ReduceTuple,rest,tailCode,toEList,List.map_append,List.append_assoc,nameSum] using
        reduceTrans_native_context (reduceTrans_append nul tailCode) caller 1
    by_cases nulByte : memoryView m.data (offset+length) = 0
    · simp only [nulByte,ite_true] at nulSelected
      have nulEmpty := reduceTrans_native_context (reduceTrans_append empty tailCode) caller 1
      have nulChecked : ReduceTrans (s,caller,[.local 1 f [.label 1 [] rest]])
          (s,caller,[.local 1 f [.label 1 [] tailCode]]) := by
        simpa only [ReduceTrans,ReduceTuple,nulByte,ite_true,List.nil_append] using
          nulSelected.trans nulEmpty
      have openBlock : Reduce s f [.basic (.block (.result none) [.loop (.result none) EqTokenBody.loopBody])]
          s f [.label 0 [] [eqTokenLoopInstruction]] :=
        Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
      have openLoop : Reduce s f [eqTokenLoopInstruction]
          s f [eqTokenLoopLabel (toEList EqTokenBody.loopBody)] :=
        Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
      have opened : ReduceTrans (s,caller,[.local 1 f [.label 1 [] tailCode]])
          (s,caller,eqTokenLoopCode f (toEList EqTokenBody.loopBody)) := by
        have first : ReduceTuple (s,caller,[.local 1 f [.label 1 [] tailCode]])
            (s,caller,[.local 1 f [.label 1 [] [.label 0 [] [eqTokenLoopInstruction],const32 1]]]) := by
          simpa only [ReduceTuple,tailCode,EqTokenBody.compareLoop,toEList,List.map_append,List.map_cons,
            List.map_nil,List.cons_append,List.nil_append,const32] using
            reduce_native_context (reduce_append openBlock [const32 1]) caller 1
        have second : ReduceTuple (s,caller,[.local 1 f [.label 1 [] [.label 0 [] [eqTokenLoopInstruction],const32 1]]])
            (s,caller,eqTokenLoopCode f (toEList EqTokenBody.loopBody)) := by
          simpa only [ReduceTuple,eqTokenLoopCode,List.cons_append,List.nil_append] using
            reduce_native_context (reduce_append (reduce_label_context openLoop 0) [const32 1]) caller 1
        exact .tail (.tail .refl first) second
      have fullLoop := eq_token_loop_correct s caller f m offset scratch 0 length address global
        savedOffset savedI (by simpa only [Nat.zero_add] using savedLength) locals binding found value memoryBinding memoryFound
        (by simpa only [Nat.add_zero] using nameFits) (by simpa only [Nat.add_zero] using tokenFits)
        (by omega) (by simpa only [Nat.add_zero] using tokenRoom)
      simpa only [ReduceTrans,ReduceTuple,eqTokenResult,atom,nulByte,ite_true] using ((checked.trans nulChecked).trans opened).trans fullLoop
    · simp only [nulByte,ite_false] at nulSelected
      have fail := eq_token_no_return s caller f tailCode
      have resultZero : eqTokenResult m offset scratch length = false := by
        unfold eqTokenResult
        rw [if_pos atom,if_neg nulByte]
      rw [resultZero]
      change ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList EqTokenBody.body)]]) (s,caller,[const32 0])
      exact (checked.trans nulSelected).trans fail
  · simp only [atom,ite_false] at selected
    have fail := eq_token_no_return s caller f rest
    simpa only [ReduceTrans,ReduceTuple,eqTokenResult,atom,ite_false,wasmBool,Bool.false_eq_true,Int.zero,BitVec.ofNat_eq_ofNat] using selected.trans fail

/-- Actual call27 with its one zero-initialized local, through the original caller return.
The exact function bytes are certified separately by Binary.eqToken_decoded. -/
theorem eq_token_correct (s : StoreRecord) (caller : Frame) (m : Memory) (inst : Instance)
    (offset scratch length : Nat) (functionAddress globalAddress : Nat) (global : Global)
    (instanceEq : caller.inst = inst)
    (functionBinding : inst.funcs[27]? = some functionAddress)
    (functionFound : s.funcs[functionAddress]? = some
      (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EqTokenBody.body))
    (globalBinding : inst.globs[9]? = some globalAddress) (globalFound : s.globals[globalAddress]? = some global)
    (globalValue : global.val = .int32 (BitVec.ofNat 32 scratch))
    (memoryBinding : inst.memory[0]? = some 0) (memoryFound : s.mems[0]? = some m)
    (nameFits : offset+length < 4294967296) (tokenFits : scratch+length < 4294967296)
    (nameRoom : offset+length+1 ≤ lengthMem m) (tokenRoom : scratch+length ≤ lengthMem m) :
    ReduceTrans (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 length),.basic (.call 27)])
      (s,caller,[const32 (wasmBool (eqTokenResult m offset scratch length))]) := by
  let args : List Wasm.Value := [.int32 (BitVec.ofNat 32 offset),.int32 (BitVec.ofNat 32 length)]
  let f : Frame := {locs := args ++ nZeros [.i32],inst := inst}
  have callStep : ReduceTuple
      (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 length),.basic (.call 27)])
      (s,caller,vToEList args ++ [.invoke functionAddress]) := by
    simpa only [ReduceTuple,args,vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using
      reduce_context (Reduce.call (by rw [instanceEq]; exact functionBinding)) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,caller,vToEList args ++ [.invoke functionAddress])
      (s,caller,[.local 1 f [.label 1 [] (toEList EqTokenBody.body)]]) := by
    exact Reduce.invokeNative (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EqTokenBody.body)
      [.i32,.i32] [.i32] args 2 1 (nZeros [.i32]) inst functionFound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have body := eq_token_body_correct s caller f m offset scratch length globalAddress global
    (by simp [f,args,nZeros,bitzero]) (by simp [f,args,nZeros,bitzero]) (by simp [f,args,nZeros,bitzero]) (by simp [f,args,nZeros,bitzero])
    globalBinding globalFound globalValue memoryBinding memoryFound nameFits tokenFits nameRoom tokenRoom
  have entered : ReduceTrans
      (s,caller,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 length),.basic (.call 27)])
      (s,caller,[.local 1 f [.label 1 [] (toEList EqTokenBody.body)]]) := .tail (.tail .refl callStep) invoke
  exact entered.trans body

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.eq_token_body_correct

#print axioms SectorLisp.WasmBridge.eq_token_correct
