import SectorLispWasm.InternNulCorrect
import SectorLispWasm.InternNames
import SectorLispWasm.ScanNames

namespace SectorLisp.WasmBridge
open Wasm

def internNewSuffix : Wasm.Expr := InternBody.newEntry ++ InternBody.capacity ++ InternBody.copyEntry ++
  InternBody.copyLoop ++ InternBody.finish

/-- The actual cursor/global-frontier unsigned comparison and break. -/
theorem intern_dynamic_test (s : StoreRecord) (f : Frame) (offset finish : Nat) (frontier : Global)
    (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)))
    (binding : f.inst.globs[2]? = some 2) (found : s.globals[2]? = some frontier)
    (value : frontier.val = .int32 (BitVec.ofNat 32 finish))
    (offsetFits : offset < 4294967296) (finishFits : finish < 4294967296) :
    ReduceTrans (s,f,toEList InternBody.nameTest)
      (s,f,if offset < finish then [] else [.basic (.br 1)]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.ge .u)))
  let branch : AdministrativeInstruction := .basic (.brIf 1)
  have read : ReduceTuple (s,f,toEList InternBody.nameTest)
      (s,f,[const32 (BitVec.ofNat 32 offset),.basic (.getGlobal 2),cmp,branch]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.getGlobal 2),cmp,branch]
  have globalRead : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 offset),.basic (.getGlobal 2),cmp,branch])
      (s,f,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 finish),cmp,branch]) := by
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_context (global_read_step s f 2 2 frontier binding found) [const32 (BitVec.ofNat 32 offset)] [cmp,branch] rfl
  have comparison : appRelop (.i (.ge .u)) (.int32 (BitVec.ofNat 32 offset)) (.int32 (BitVec.ofNat 32 finish)) =
      Bool.not (decide (offset < finish)) := by
    change Bool.not (decide ((BitVec.ofNat 32 offset).toNat < (BitVec.ofNat 32 finish).toNat)) = _
    rw [show (BitVec.ofNat 32 offset).toNat=offset from Nat.mod_eq_of_lt offsetFits,
      show (BitVec.ofNat 32 finish).toNat=finish from Nat.mod_eq_of_lt finishFits]
  have compared : ReduceTuple
      (s,f,[const32 (BitVec.ofNat 32 offset),const32 (BitVec.ofNat 32 finish),cmp,branch])
      (s,f,[const32 (wasmBool (Bool.not (decide (offset < finish)))),branch]) := by
    simpa only [ReduceTuple,const32,cmp,comparison,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.relop (v1 := .int32 (BitVec.ofNat 32 offset))
        (v2 := .int32 (BitVec.ofNat 32 finish)) (t := .i32) (op := .i (.ge .u)) rfl rfl rfl)) [branch]
  have path : ReduceTrans (s,f,toEList InternBody.nameTest)
      (s,f,[const32 (wasmBool (Bool.not (decide (offset < finish)))),branch]) := .tail (.tail (.tail .refl read) globalRead) compared
  by_cases before : offset < finish
  · have skip : ReduceTuple (s,f,[const32 (wasmBool (Bool.not (decide (offset < finish)))),branch]) (s,f,[]) := by
      rw [show decide (offset < finish)=true from decide_eq_true before]
      change Reduce s f [const32 0,.basic (.brIf 1)] s f []
      exact .simple (.brIfFalse rfl)
    simpa only [ReduceTrans,ReduceTuple,before,ite_true] using path.tail skip
  · have take : ReduceTuple (s,f,[const32 (wasmBool (Bool.not (decide (offset < finish)))),branch])
        (s,f,[.basic (.br 1)]) := by
      rw [show decide (offset < finish)=false from decide_eq_false before]
      change Reduce s f [const32 1,.basic (.brIf 1)] s f [.basic (.br 1)]
      exact .simple (.brIfTrue (by decide))
    simpa only [ReduceTrans,ReduceTuple,before,ite_false] using path.tail take

def internDynamicLoopInstruction : AdministrativeInstruction := .basic (.loop (.result none) InternBody.nameBody)
def internDynamicLoopLabel (code : List AdministrativeInstruction) : AdministrativeInstruction :=
  .label 0 [internDynamicLoopInstruction] code
def internDynamicCode (f : Frame) (code : List AdministrativeInstruction) : List AdministrativeInstruction :=
  [.local 1 f [.label 1 [] ([.label 0 [] [internDynamicLoopLabel code]] ++ toEList internNewSuffix)]]

/-- Lift all real internal and host transitions into the original dynamic-loop/native context. -/
theorem intern_dynamic_context {b : HostBindings} {acts : List BrowserAction}
    {s s' : StoreRecord} {f f' caller : Frame} {w w' : HostWorld} {es es' : List AdministrativeInstruction}
    (run : BrowserRun b acts ⟨s,f,es,w⟩ ⟨s',f',es',w'⟩) :
    BrowserRun b acts ⟨s,caller,internDynamicCode f es,w⟩ ⟨s',caller,internDynamicCode f' es',w'⟩ := by
  exact browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_label run 0 [internDynamicLoopInstruction]) 0 [])
      (toEList internNewSuffix)) 1 []) caller 1

/-- A successful iteration reopens its real loop before the next source-induction step. -/
theorem intern_dynamic_repeat {b : HostBindings} {acts : List BrowserAction}
    {s : StoreRecord} {f f' caller : Frame} {w : HostWorld}
    (run : BrowserRun b acts ⟨s,f,toEList InternBody.nameBody,w⟩ ⟨s,f',[.basic (.br 0)],w⟩) :
    ∃ actions, BrowserRun b actions ⟨s,caller,internDynamicCode f (toEList InternBody.nameBody),w⟩
      ⟨s,caller,internDynamicCode f' (toEList InternBody.nameBody),w⟩ := by
  have branch : Reduce s f' [internDynamicLoopLabel [.basic (.br 0)]] s f' [internDynamicLoopInstruction] := by
    exact .simple (.br (vs := []) (n := 0) (es := [internDynamicLoopInstruction]) 0 (.base [] []) rfl rfl
      (by simp [lfilled,lfill,constList]))
  have reopen : Reduce s f' [internDynamicLoopInstruction] s f' [internDynamicLoopLabel (toEList InternBody.nameBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have step1 : ReduceTuple (s,caller,internDynamicCode f' [.basic (.br 0)])
      (s,caller,[.local 1 f' [.label 1 [] ([.label 0 [] [internDynamicLoopInstruction]] ++ toEList internNewSuffix)]]) := by
    simpa only [ReduceTuple,internDynamicCode] using reduce_native_context
      (reduce_append (reduce_label_context branch 0) (toEList internNewSuffix)) caller 1
  have step2 : ReduceTuple
      (s,caller,[.local 1 f' [.label 1 [] ([.label 0 [] [internDynamicLoopInstruction]] ++ toEList internNewSuffix)]])
      (s,caller,internDynamicCode f' (toEList InternBody.nameBody)) := by
    simpa only [ReduceTuple,internDynamicCode] using reduce_native_context
      (reduce_append (reduce_label_context reopen 0) (toEList internNewSuffix)) caller 1
  exact ⟨_,BrowserRun.tail (BrowserRun.tail (intern_dynamic_context run) (.internal step1)) (.internal step2)⟩

/-- A match returns through the original if, loop, block and function labels. -/
theorem intern_dynamic_return (s : StoreRecord) (caller f : Frame) (symbol : I32)
    (rest : List AdministrativeInstruction) :
    Reduce s caller (internDynamicCode f ([.label 0 [] [const32 symbol,.basic .return_]] ++ rest))
      s caller [const32 symbol] := by
  exact .simple (ReduceSimple.return_ 4
    (.rec_ [] 1 [] (.rec_ [] 0 [] (.rec_ [] 0 [internDynamicLoopInstruction]
      (.rec_ [] 0 [] (.base [] []) rest) []) (toEList internNewSuffix)) [])
    (by simp [constList,isConst,const32]) rfl
    (by simp [internDynamicCode,internDynamicLoopLabel,lfilled,lfill,constList,const32]))


/-- All dynamic names missing exits the real outer block into new-name allocation. -/
theorem intern_dynamic_finish (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (finish : Nat) (frontier : Global) (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 finish)))
    (binding : f.inst.globs[2]? = some 2) (found : s.globals[2]? = some frontier)
    (value : frontier.val = .int32 (BitVec.ofNat 32 finish)) (fits : finish < 4294967296) :
    ∃ actions, BrowserRun b actions ⟨s,caller,internDynamicCode f (toEList InternBody.nameBody),w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList internNewSuffix)]],w⟩ := by
  let rest := toEList (InternBody.check ++ InternBody.nulLoop ++ InternBody.nameAdvance)
  have test := intern_dynamic_test s f finish finish frontier saved binding found value fits fits
  simp only [Nat.lt_irrefl,ite_false] at test
  have done : ReduceTrans (s,f,toEList InternBody.nameBody) (s,f,[.basic (.br 1)] ++ rest) := by
    simpa only [ReduceTrans,ReduceTuple,InternBody.nameBody,toEList,List.map_append,List.append_assoc,rest] using
      reduceTrans_append test rest
  obtain ⟨acts,run,_⟩ := browser_run_of_reduceTrans done b w
  have leave : Reduce s f [.label 0 [] [internDynamicLoopLabel ([.basic (.br 1)] ++ rest)]] s f [] := by
    exact .simple (.br (vs := []) (n := 0) (es := []) 1
      (.rec_ [] 0 [internDynamicLoopInstruction] (.base [] rest) []) rfl rfl
      (by simp [internDynamicLoopLabel,lfilled,lfill,constList]))
  have leaveStep : ReduceTuple (s,caller,internDynamicCode f ([.basic (.br 1)] ++ rest))
      (s,caller,[.local 1 f [.label 1 [] (toEList internNewSuffix)]]) := by
    simpa only [ReduceTuple,internDynamicCode,List.nil_append] using
      reduce_native_context (reduce_append leave (toEList internNewSuffix)) caller 1
  exact ⟨_,BrowserRun.tail (intern_dynamic_context run) (.internal leaveStep)⟩

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.intern_dynamic_test

#print axioms SectorLisp.WasmBridge.intern_dynamic_context

#print axioms SectorLisp.WasmBridge.intern_dynamic_repeat

#print axioms SectorLisp.WasmBridge.intern_dynamic_return

#print axioms SectorLisp.WasmBridge.intern_dynamic_finish
