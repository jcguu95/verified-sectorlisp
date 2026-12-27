import SectorLispWasm.NativeLocalSlots
import SectorLispWasm.StatefulFrameOrigins
import IrisWasm.Helpers.IrisWasmDeterm
namespace SectorLisp.WasmBridge.ApplicationMarkOrigins
open Wasm IrisWasm.Helpers.ReduceDetPrelude
set_option maxRecDepth 100000 in
/-- Exact actual allocated application20 closure. -/
theorem allocated_application : RepairedInitialization.allocated.funcs[20]?=
 some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32,.i32] [.i32])
  [.i32,.i32,.i32] EvalCallBody.application) := by
 decide +kernel

private theorem flat_local_slice (args : List Wasm.Value) (arity : Nat) (created : Frame)
 (body : List AdministrativeInstruction) {depth : Nat} {hole : Lholed} {code next : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code (vToEList args++[.invoke 20]))
 (refilled : LfilledInd depth hole next [.local arity created body]) :
 code=vToEList args++[.invoke 20] ∧ next=[.local arity created body] := by
 generalize sourceEq : vToEList args++[AdministrativeInstruction.invoke 20]=whole at filled
 generalize resultEq : [AdministrativeInstruction.local arity created body]=final at refilled
 cases filled with
 | lfilledBase pre code post constant =>
  cases refilled
  have preNil : pre=[] := by
   cases pre with
   | nil => rfl
   | cons first rest =>
    have parts : isConst first=true ∧ constList rest=true := by simpa [constList] using constant
    have constFirst := parts.1
    have firstEq : first=.local arity created body := by
     simpa using (congrArg List.head? resultEq).symm
    rw [firstEq] at constFirst
    simp [isConst] at constFirst
  subst pre
  cases next with
  | nil =>
   have postEq : post=[.local arity created body] := by simpa using resultEq.symm
   have forbidden : .local arity created body ∉ vToEList args++[.invoke 20] := by simp [vToEList]
   exact False.elim (forbidden (by rw [sourceEq,postEq];simp))
  | cons first rest =>
   have result : first=.local arity created body ∧ rest++post=[] := by simpa using resultEq.symm
   have tails : rest=[] ∧ post=[] := by simpa using result.2
   obtain ⟨restNil,postNil⟩ := tails
   subst rest;subst post
   exact ⟨by simp,by simp [result.1]⟩
 | lfilledRec depth pre n continuation hole post code inner constant filled =>
  have forbidden : .label n continuation inner ∉ vToEList args++[.invoke 20] := by simp [vToEList]
  exact False.elim (forbidden (by rw [sourceEq];simp))

private theorem flat_local_close {G : Prop} {s s' S S' : StoreRecord} {f f' F F' : Frame}
 {depth : Nat} {hole : Lholed} {code next whole final : List AdministrativeInstruction}
 {args : List Wasm.Value} {arity : Nat} {created : Frame} {body : List AdministrativeInstruction}
 (filled : lfilled depth hole code whole=true) (refilled : lfilled depth hole next final=true)
 (equal : (s,f,whole,s',f',final)=(S,F,vToEList args++[.invoke 20],S',F',[.local arity created body]))
 (ih : (s,f,code,s',f',next)=(S,F,vToEList args++[.invoke 20],S',F',[.local arity created body]) → G) : G := by
 simp only [Prod.mk.injEq] at equal
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := equal
 obtain ⟨source,result⟩ := flat_local_slice args arity created body
  ((lfilled_Ind_Equivalent _ _ _ _).mp filled) ((lfilled_Ind_Equivalent _ _ _ _).mp refilled)
 exact ih (by simp [source,result])

private theorem native_shape {store : StoreRecord} {cl : FunctionClosure}
 {owner : Instance} {t1s t2s locals : List ValueType} {body : List BasicInstruction}
 {values zeros : List Wasm.Value} {n m k arity : Nat} {created frame : Frame}
 {code : List AdministrativeInstruction}
 (known : store.funcs[20]?=some (.funcNative RepairedInitialization.inst
   (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32] EvalCallBody.application))
 (observed : store.funcs[20]?=some cl)
 (closure : cl=.funcNative owner (.tf t1s t2s) locals body)
 (valueLength : values.length=n) (localLength : locals.length=k)
 (inputLength : t1s.length=n) (outputLength : t2s.length=m)
 (zeroValues : nZeros locals=zeros) (createdInst : created.inst=owner)
 (createdLocals : created.locs=values++zeros)
 (result : [AdministrativeInstruction.local m created [.label m [] (toEList body)]]=
   [.local arity frame code]) :
 frame.inst=RepairedInitialization.inst ∧ frame.locs.length=6 ∧ arity=1 ∧
 code=[.label 1 [] (toEList EvalCallBody.application)] := by
 have actual := Option.some.inj (observed.symm.trans known)
 rw [closure] at actual
 simp only [FunctionClosure.funcNative.injEq,FunctionType.tf.injEq] at actual
 obtain ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ := actual
 have valuesLength : values.length=3 := by simpa using valueLength.trans inputLength.symm
 have zerosLength : zeros.length=3 := by rw [←zeroValues];rfl
 have resultArity : m=1 := by simpa using outputLength.symm
 simp only [List.cons.injEq,AdministrativeInstruction.local.injEq,and_true] at result
 obtain ⟨rfl,rfl,rfl⟩ := result
 simp_all
 omega

/-- Every concrete native20 entry has the actual six-local frame and exact body. -/
theorem entry_shape (store : StoreRecord) (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity store frame code) :
 frame.inst=RepairedInitialization.inst ∧ frame.locs.length=6 ∧ arity=1 ∧
 code=[.label 1 [] (toEList EvalCallBody.application)] := by
 cases entry with
 | @native caller args owner tf locals body fixed lookup step shape =>
  have actual := lookup
  rw [fixed,allocated_application] at actual
  simp only [Option.some.injEq,FunctionClosure.funcNative.injEq] at actual
  obtain ⟨rfl,rfl,rfl,rfl⟩ := actual
  have generalized := reduce_gen step
  clear step
  obtain ⟨_,_,_,_,_,_,equal,step⟩ := generalized
  revert equal
  induction step
  case invokeNative w1 w2 w3 w4 w5 w6 address cl t1s t2s ts es ves vcs n m k zs s f created owner hLookup hClosure hVes hVcs hTs hT1 hT2 hZeros hInst hLocs =>
   intro equal
   rdp_close equal
   exact native_shape lookup hLookup hClosure hVcs hTs hT1 hT2 hZeros hInst hLocs (by assumption)
  all_goals intro equal
  all_goals first
   | (cases ‹ReduceSimple _ _› <;> rdp_close equal)
   | (exact flat_local_close (by assumption) (by assumption) equal (by assumption))
   | rdp_close equal
  all_goals simp_all [nZeros]
  all_goals omega
end SectorLisp.WasmBridge.ApplicationMarkOrigins
#print axioms SectorLisp.WasmBridge.ApplicationMarkOrigins.allocated_application
#print axioms SectorLisp.WasmBridge.ApplicationMarkOrigins.entry_shape
