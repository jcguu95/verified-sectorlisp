import SectorLispWasm.InternArithmetic

namespace SectorLisp.WasmBridge
open Wasm

/-- The concrete builtin-loop test falls through below its twelve entries. -/
theorem intern_builtin_continue (s : StoreRecord) (f : Frame) (i : Nat)
    (saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i))) (before : i < 12) :
    ReduceTrans (s,f,toEList InternBody.builtinTest) (s,f,[]) := by
  have cmp := local_constant_comparison s f 1 (BitVec.ofNat 32 i) 12 (.ge .u) saved
  have zero : appRelop (.i (.ge .u)) (.int32 (BitVec.ofNat 32 i)) (.int32 12) = false := by
    change Bool.not (decide ((BitVec.ofNat 32 i).toNat < 12)) = false
    rw [show (BitVec.ofNat 32 i).toNat=i from Nat.mod_eq_of_lt (by omega)]
    simp [before]
  rw [zero] at cmp
  have start : ReduceTrans (s,f,toEList InternBody.builtinTest) (s,f,[const32 0,.basic (.brIf 1)]) := by
    simpa only [InternBody.builtinTest,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,zero,wasmBool,
      Bool.false_eq_true,ite_false,Int.zero,BitVec.ofNat_eq_ofNat] using reduceTrans_append cmp [.basic (.brIf 1)]
  exact start.tail (.simple (.brIfFalse rfl))

/-- Entry twelve exits the actual outer block. -/
theorem intern_builtin_done (s : StoreRecord) (f : Frame)
    (saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 12))) :
    ReduceTrans (s,f,toEList InternBody.builtinTest) (s,f,[.basic (.br 1)]) := by
  have cmp := local_constant_comparison s f 1 (BitVec.ofNat 32 12) 12 (.ge .u) saved
  have one : appRelop (.i (.ge .u)) (.int32 (BitVec.ofNat 32 12)) (.int32 12) = true := rfl
  rw [one] at cmp
  have start : ReduceTrans (s,f,toEList InternBody.builtinTest) (s,f,[const32 1,.basic (.brIf 1)]) := by
    simpa only [InternBody.builtinTest,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,one,wasmBool,
      ite_true,Int.one,BitVec.ofNat_eq_ofNat] using reduceTrans_append cmp [.basic (.brIf 1)]
  exact start.tail (.simple (.brIfTrue (by decide)))

/-- Original increment/local assignment, retaining the actual loop branch. -/
theorem intern_builtin_advance (s : StoreRecord) (f : Frame) (i : Nat)
    (savedCursor : f.locs[1]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 1 < f.locs.length) :
    ReduceTrans (s,f,toEList InternBody.builtinAdvance)
      (s,setLocalFrame f 1 (.int32 (BitVec.ofNat 32 (i+1))),[.basic (.br 0)]) := by
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setLocal 1)
  let branch : AdministrativeInstruction := .basic (.br 0)
  have h1 : ReduceTuple (s,f,toEList InternBody.builtinAdvance)
      (s,f,[const32 (BitVec.ofNat 32 i),const32 1,add,put,branch]) := by
    simpa only [ReduceTuple,InternBody.builtinAdvance,toEList,const32,add,put,branch,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal savedCursor) [const32 1,add,put,branch]
  have addition : BitVec.ofNat 32 i+1 = BitVec.ofNat 32 (i+1) := by
    change BitVec.ofNat 32 i+BitVec.ofNat 32 1 = _
    exact (BitVec.ofNat_add i 1).symm
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 i),const32 1,add,put,branch])
      (s,f,[const32 (BitVec.ofNat 32 (i+1)),put,branch]) := by
    simpa only [ReduceTuple,add,put,branch,addition,List.cons_append,List.nil_append] using
      reduce_append (add_step s f (BitVec.ofNat 32 i) 1) [put,branch]
  have h3 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (i+1)),put,branch])
      (s,setLocalFrame f 1 (.int32 (BitVec.ofNat 32 (i+1))),[branch]) := by
    simpa only [ReduceTuple,const32,put,List.cons_append,List.nil_append] using
      reduce_append (Reduce.setLocal (s := s) (f := f) (f' := setLocalFrame f 1 (.int32 (BitVec.ofNat 32 (i+1)))) (i := 1) (v := .int32 (BitVec.ofNat 32 (i+1))) rfl locals rfl) [branch]
  exact .tail (.tail (.tail .refl h1) h2) h3


def internBuiltinLoopInstruction : AdministrativeInstruction := .basic (.loop (.result none) InternBody.builtinBody)
def internBuiltinLoopLabel (code : List AdministrativeInstruction) : AdministrativeInstruction :=
  .label 0 [internBuiltinLoopInstruction] code
def internBuiltinCode (f : Frame) (code : List AdministrativeInstruction) : List AdministrativeInstruction :=
  [.local 1 f [.label 1 [] ([.label 0 [] [internBuiltinLoopLabel code]] ++ toEList InternBody.suffix)]]

/-- Lift all real internal and host transitions into the original builtin-loop/native context. -/
theorem intern_builtin_context {b : HostBindings} {acts : List BrowserAction}
    {s s' : StoreRecord} {f f' caller : Frame} {w w' : HostWorld} {es es' : List AdministrativeInstruction}
    (run : BrowserRun b acts ⟨s,f,es,w⟩ ⟨s',f',es',w'⟩) :
    BrowserRun b acts ⟨s,caller,internBuiltinCode f es,w⟩ ⟨s',caller,internBuiltinCode f' es',w'⟩ := by
  exact browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_label run 0 [internBuiltinLoopInstruction]) 0 [])
      (toEList InternBody.suffix)) 1 []) caller 1

/-- A successful iteration reopens its real loop before the next source-induction step. -/
theorem intern_builtin_repeat {b : HostBindings} {acts : List BrowserAction}
    {s : StoreRecord} {f f' caller : Frame} {w : HostWorld}
    (run : BrowserRun b acts ⟨s,f,toEList InternBody.builtinBody,w⟩ ⟨s,f',[.basic (.br 0)],w⟩) :
    ∃ actions, BrowserRun b actions ⟨s,caller,internBuiltinCode f (toEList InternBody.builtinBody),w⟩
      ⟨s,caller,internBuiltinCode f' (toEList InternBody.builtinBody),w⟩ := by
  have branch : Reduce s f' [internBuiltinLoopLabel [.basic (.br 0)]] s f' [internBuiltinLoopInstruction] := by
    exact .simple (.br (vs := []) (n := 0) (es := [internBuiltinLoopInstruction]) 0 (.base [] []) rfl rfl
      (by simp [lfilled,lfill,constList]))
  have reopen : Reduce s f' [internBuiltinLoopInstruction] s f' [internBuiltinLoopLabel (toEList InternBody.builtinBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have step1 : ReduceTuple (s,caller,internBuiltinCode f' [.basic (.br 0)])
      (s,caller,[.local 1 f' [.label 1 [] ([.label 0 [] [internBuiltinLoopInstruction]] ++ toEList InternBody.suffix)]]) := by
    simpa only [ReduceTuple,internBuiltinCode] using reduce_native_context
      (reduce_append (reduce_label_context branch 0) (toEList InternBody.suffix)) caller 1
  have step2 : ReduceTuple
      (s,caller,[.local 1 f' [.label 1 [] ([.label 0 [] [internBuiltinLoopInstruction]] ++ toEList InternBody.suffix)]])
      (s,caller,internBuiltinCode f' (toEList InternBody.builtinBody)) := by
    simpa only [ReduceTuple,internBuiltinCode] using reduce_native_context
      (reduce_append (reduce_label_context reopen 0) (toEList InternBody.suffix)) caller 1
  exact ⟨_,BrowserRun.tail (BrowserRun.tail (intern_builtin_context run) (.internal step1)) (.internal step2)⟩

/-- A match returns through the original if, loop, block and function labels. -/
theorem intern_builtin_return (s : StoreRecord) (caller f : Frame) (symbol : I32)
    (rest : List AdministrativeInstruction) :
    Reduce s caller (internBuiltinCode f ([.label 0 [] [const32 symbol,.basic .return_]] ++ rest))
      s caller [const32 symbol] := by
  exact .simple (ReduceSimple.return_ 4
    (.rec_ [] 1 [] (.rec_ [] 0 [] (.rec_ [] 0 [internBuiltinLoopInstruction]
      (.rec_ [] 0 [] (.base [] []) rest) []) (toEList InternBody.suffix)) [])
    (by simp [constList,isConst,const32]) rfl
    (by simp [internBuiltinCode,internBuiltinLoopLabel,lfilled,lfill,constList,const32]))

/-- When no builtin matches, execution reaches the original dynamic-name suffix. -/
theorem intern_builtin_finish (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 12))) :
    ∃ actions, BrowserRun b actions ⟨s,caller,internBuiltinCode f (toEList InternBody.builtinBody),w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList InternBody.suffix)]],w⟩ := by
  let rest := toEList (InternBody.builtinAddress ++ InternBody.check ++ InternBody.builtinAdvance)
  have done : ReduceTrans (s,f,toEList InternBody.builtinBody) (s,f,[.basic (.br 1)] ++ rest) := by
    simpa only [InternBody.builtinBody,toEList,List.map_append,List.append_assoc,rest] using
      reduceTrans_append (intern_builtin_done s f saved) rest
  obtain ⟨acts,run,_⟩ := browser_run_of_reduceTrans done b w
  have leave : Reduce s f [.label 0 [] [internBuiltinLoopLabel ([.basic (.br 1)] ++ rest)]] s f [] := by
    exact .simple (.br (vs := []) (n := 0) (es := []) 1
      (.rec_ [] 0 [internBuiltinLoopInstruction] (.base [] rest) []) rfl rfl
      (by simp [internBuiltinLoopLabel,lfilled,lfill,constList]))
  have leaveStep : ReduceTuple (s,caller,internBuiltinCode f ([.basic (.br 1)] ++ rest))
      (s,caller,[.local 1 f [.label 1 [] (toEList InternBody.suffix)]]) := by
    simpa only [ReduceTuple,internBuiltinCode,List.nil_append] using
      reduce_native_context (reduce_append leave (toEList InternBody.suffix)) caller 1
  exact ⟨_,BrowserRun.tail (intern_builtin_context run) (.internal leaveStep)⟩

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.intern_builtin_continue

#print axioms SectorLisp.WasmBridge.intern_builtin_done

#print axioms SectorLisp.WasmBridge.intern_builtin_advance

#print axioms SectorLisp.WasmBridge.intern_builtin_context

#print axioms SectorLisp.WasmBridge.intern_builtin_repeat

#print axioms SectorLisp.WasmBridge.intern_builtin_return

#print axioms SectorLisp.WasmBridge.intern_builtin_finish
