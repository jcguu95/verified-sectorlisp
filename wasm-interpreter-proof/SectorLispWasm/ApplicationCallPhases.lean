import SectorLispWasm.ApplicationChildBarrier
namespace SectorLisp.WasmBridge.ApplicationCallPhases
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude

/-- Resolve the actual call at this phase, preserving its preceding constants,
passive suffix and parent frame. The binding is the actual instance lookup. -/
theorem resolve_step (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index address : Nat) (front tail : List AdministrativeInstruction) (constant : constList front=true)
 (binding : caller.inst.funcs[index]?=some address) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,caller,[.label 1 [] (front++ .basic (.call index)::tail)],world⟩ current) :
 action=.internal ∧ current=⟨store,caller,[.label 1 [] (front++ .invoke address::tail)],world⟩ := by
 have flat : Reduce store caller (front++ .basic (.call index)::tail) store caller (front++ .invoke address::tail) := by
  simpa [List.append_assoc] using SectorLisp.WasmBridge.reduce_context (Reduce.call binding) front tail constant
 have known : Reduce store caller [.label 1 [] (front++ .basic (.call index)::tail)] store caller
  [.label 1 [] (front++ .invoke address::tail)] :=
  Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) flat
   (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])
 have first : firstInstr [.label 1 [] (front++ .basic (.call index)::tail)]=some (.basic (.call index),1) := by
  apply firstInstr_label
  rw [first_instr_const _ _ constant]
  simp [firstInstr,firstInstrInstr,findFirstSome]
 cases actual with
 | internal actual =>
  rcases reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · obtain ⟨memory,depth,impossible⟩ := grow
    rw [first] at impossible
    simp at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    rw [first] at impossible
    simp at impossible
 | host pending response =>
  have inner : toVal (front++ .basic (.call index)::tail)=none :=
   to_val_None_prepend_const front _ constant (by simp [toVal,toValInstr,mergeValuesList])
  have absent := to_val_None_label 1 [] _ inner
  rw [absent] at pending
  contradiction

/-- The actual native invoke creates the exact child frame/body of its closure.
Input length is the foundation's native-call premise; no future child execution
or numeric seed bound is assumed. Uniqueness is only at this invoke opcode. -/
theorem native_step (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (address : Nat) (owner : Instance) (params results locals : List ValueType) (body : Wasm.Expr)
 (args : List Wasm.Value) (tail : List AdministrativeInstruction)
 (lookup : store.funcs[address]?=some (.funcNative owner (.tf params results) locals body))
 (inputLength : args.length=params.length) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,caller,[.label 1 [] (vToEList args++ .invoke address::tail)],world⟩ current) :
 action=.internal ∧ current=⟨store,caller,[.label 1 [] (.local results.length
  {inst:=owner,locs:=args++nZeros locals} [.label results.length [] (toEList body)]::tail)],world⟩ := by
 let created : Frame := {inst:=owner,locs:=args++nZeros locals}
 have flat : Reduce store caller (vToEList args++[.invoke address]) store caller
  [.local results.length created [.label results.length [] (toEList body)]] :=
  Reduce.invokeNative (.funcNative owner (.tf params results) locals body) params locals args args.length locals.length
   (nZeros locals) owner lookup rfl rfl rfl rfl inputLength.symm rfl rfl rfl rfl
 have inner : Reduce store caller (vToEList args++ .invoke address::tail) store caller
  (.local results.length created [.label results.length [] (toEList body)]::tail) := by
  simpa [List.append_assoc] using SectorLisp.WasmBridge.reduce_append flat tail
 have known : Reduce store caller [.label 1 [] (vToEList args++ .invoke address::tail)] store caller
  [.label 1 [] (.local results.length created [.label results.length [] (toEList body)]::tail)] :=
  Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) inner
   (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])
 have first : firstInstr [.label 1 [] (vToEList args++ .invoke address::tail)]=some (.invoke address,1) := by
  apply firstInstr_label
  rw [first_instr_const _ _ (v_to_e_is_const_list args)]
  simp [firstInstr,firstInstrInstr,findFirstSome]
 cases actual with
 | internal actual =>
  rcases reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · obtain ⟨memory,depth,impossible⟩ := grow
    rw [first] at impossible
    simp at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    rw [first] at impossible
    simp at impossible
 | host pending response =>
  have innerNone : toVal (vToEList args++ .invoke address::tail)=none :=
   to_val_None_prepend_const _ _ (v_to_e_is_const_list args) (by simp [toVal,toValInstr,mergeValuesList])
  have absent := to_val_None_label 1 [] _ innerNone
  rw [absent] at pending
  contradiction

/-- The actual Evlis17 invoke takes its two actual read values and introduces
one-result child scope. Closure/body lookup remains explicit at this primitive. -/
theorem evlis_step (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (locals : List ValueType) (body : Wasm.Expr) (arguments environment : Wasm.Value)
 (tail : List AdministrativeInstruction)
 (lookup : store.funcs[17]?=some (.funcNative owner (.tf [.i32,.i32] [.i32]) locals body))
 (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,caller,[.label 1 []
  ([.basic (.const arguments),.basic (.const environment),.invoke 17]++tail)],world⟩ current) :
 action=.internal ∧ current=⟨store,caller,[.label 1 [] (.local 1
  {inst:=owner,locs:=[arguments,environment]++nZeros locals} [.label 1 [] (toEList body)]::tail)],world⟩ := by
 exact native_step b store caller world 17 owner [.i32,.i32] [.i32] locals body
  [arguments,environment] tail lookup rfl action current actual

/-- The actual Apply19 invoke takes its three actual read values and introduces
one-result child scope, with no assumed successful Apply execution. -/
theorem apply_step (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (locals : List ValueType) (body : Wasm.Expr) (function values environment : Wasm.Value)
 (tail : List AdministrativeInstruction)
 (lookup : store.funcs[19]?=some (.funcNative owner (.tf [.i32,.i32,.i32] [.i32]) locals body))
 (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,caller,[.label 1 []
  ([.basic (.const function),.basic (.const values),.basic (.const environment),.invoke 19]++tail)],world⟩ current) :
 action=.internal ∧ current=⟨store,caller,[.label 1 [] (.local 1
  {inst:=owner,locs:=[function,values,environment]++nZeros locals} [.label 1 [] (toEList body)]::tail)],world⟩ := by
 exact native_step b store caller world 19 owner [.i32,.i32,.i32] [.i32] locals body
  [function,values,environment] tail lookup rfl action current actual
end SectorLisp.WasmBridge.ApplicationCallPhases
#print axioms SectorLisp.WasmBridge.ApplicationCallPhases.resolve_step
#print axioms SectorLisp.WasmBridge.ApplicationCallPhases.native_step
#print axioms SectorLisp.WasmBridge.ApplicationCallPhases.evlis_step
#print axioms SectorLisp.WasmBridge.ApplicationCallPhases.apply_step
