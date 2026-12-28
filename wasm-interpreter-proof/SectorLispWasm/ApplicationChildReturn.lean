import SectorLispWasm.ApplicationTrapHistory
namespace SectorLisp.WasmBridge.ApplicationChildReturn
open Wasm IrisWasm JournalFrameOrigins

/-- At the SAME specified direct16 endpoint, the actual child completion must
return its declared-arity constants. Trap is excluded by its complete actual
suffix, not by a supplied child-success premise. Both projected prefixes remain. -/
theorem projected_values (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (arity : Nat) (body tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ pre record rest out childEnd bodyEnd endWorld values,
 records=pre++record::rest ∧ constList values=true ∧ values.length=arity ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,child,body,world⟩ ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (values++tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection record .internal
  ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (values++tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,caller,[.label 1 [] (values++tail)],endWorld⟩ current := by
 obtain ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,result,split,parentPrefix,childPrefix,actual,projected,suffix,cases⟩ :=
  ApplicationChildExit.projected_exit b store caller child world arity body tail records current after next run direct
 rcases cases with ⟨values,constant,length,rfl⟩ | rfl
 · exact ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,values,split,constant,length,parentPrefix,childPrefix,
    actual,projected,suffix⟩
 · exact False.elim (ApplicationTrapHistory.projected_no_direct
    (ApplicationTrapHistory.Trapped.labeled [] tail rfl) suffix direct)

/-- The actual arity1 child supplies its single value, including every actual
Core/host/growth prefix, with the SAME completion record and remaining run. -/
theorem projected_one (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (body tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,[.label 1 [] (.local 1 child body::tail)],world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ pre record rest out childEnd bodyEnd endWorld value,
 records=pre++record::rest ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,caller,[.label 1 [] (.local 1 child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,child,body,world⟩ ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection record .internal
  ⟨out,caller,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,caller,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ current := by
 obtain ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,values,split,constant,length,parentPrefix,childPrefix,actual,projected,suffix⟩ :=
  projected_values b store caller child world 1 body tail records current after next run direct
 obtain ⟨value,rfl⟩ : ∃ value, values=[.basic (.const value)] := by
  cases values with
  | nil => simp at length
  | cons head rest =>
   have restNil : rest=[] := List.eq_nil_of_length_eq_zero (by simpa using Nat.add_right_cancel length)
   subst rest
   have headConst : isConst head=true := by simpa [constList] using constant
   match head,headConst with
   | .basic (.const value),_ => exact ⟨value,rfl⟩
 exact ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,value,split,parentPrefix,childPrefix,actual,projected,suffix⟩

/-- Compose the SAME parent completion record down to the exact returned child
local and its result constants, retaining actual store/world and caller frame. -/
theorem return_embedding (record : StepRecord) (out : StoreRecord) (caller child : Frame) (world : HostWorld)
 (arity : Nat) (body values tail : List AdministrativeInstruction)
 (projected : JournalScopeHistory.Projection record .internal
  ⟨out,caller,[.label 1 [] (.local arity child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (values++tail)],world⟩) :
 Embedding record out out world caller caller [.local arity child body] values := by
 have source : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) []) [.local arity child body]
  [.label 1 [] (.local arity child body::tail)] := by
  simpa using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) [] [.local arity child body] _ rfl
   (LfilledInd.lfilledBase [] [.local arity child body] tail rfl)
 have result : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) []) values [.label 1 [] (values++tail)] := by
  simpa using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) [] values _ rfl
   (LfilledInd.lfilledBase [] values tail rfl)
 exact ⟨projected.1,projected.2.1,projected.2.2.1,projected.2.2.2.1,projected.2.2.2.2.1,
  .trans projected.2.2.2.2.2 (.label source result)⟩
end SectorLisp.WasmBridge.ApplicationChildReturn
#print axioms SectorLisp.WasmBridge.ApplicationChildReturn.projected_values
#print axioms SectorLisp.WasmBridge.ApplicationChildReturn.projected_one
#print axioms SectorLisp.WasmBridge.ApplicationChildReturn.return_embedding
