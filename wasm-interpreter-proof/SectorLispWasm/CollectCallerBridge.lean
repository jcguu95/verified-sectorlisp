import SectorLispWasm.CollectCallScopes
import SectorLispWasm.JournalFrameOrigins
import SectorLispWasm.NativeCallerGraph
import SectorLispWasm.StoreTableFrames

namespace SectorLisp.WasmBridge.CollectCallerBridge
open Wasm

def otherExport (item : ModuleExport) : Bool :=
 match item.desc with
 | .func (.funcidx index) => decide (index≠16)
 | _ => true
set_option maxRecDepth 100000 in
/-- Every actual allocated function export is distinct from collect16. -/
theorem exports_not_collect : RepairedInitialization.exports.all otherExport=true := by
 decide +kernel
/-- Export selection supplies the initial-index restriction independently of
the generic scope theorem; arbitrary direct initial collect calls remain allowed there. -/
theorem export_index_ne (item : ModuleExport) (member : item∈RepairedInitialization.exports)
 (index : Nat) (selected : item.desc=.func (.funcidx index)) : index≠16 := by
 have actual := List.all_eq_true.mp exports_not_collect item member
 simpa [otherExport,selected] using actual
private theorem frame_projection (owner : Instance) {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : CallFrameInstances.codeFrames owner whole) :
 CallFrameInstances.codeFrames owner code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have parts : CallFrameInstances.codeFrames owner pre ∧
   CallFrameInstances.codeFrames owner code ∧ CallFrameInstances.codeFrames owner post := by
   simpa [CallFrameInstances.code_append,and_assoc] using safe
  exact parts.2.1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have parts : CallFrameInstances.codeFrames owner pre ∧
   CallFrameInstances.codeFrames owner continuation ∧
   CallFrameInstances.codeFrames owner inner ∧ CallFrameInstances.codeFrames owner post := by
   simpa [CallFrameInstances.code_append,CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames,and_assoc] using safe
  exact ih parts.2.2.1


/-- Exact Core result slices project actual current/nested frame instances. -/
theorem slice_result_frames (owner : Instance) (outer outerAfter frame after : Frame)
 (whole final code next : List AdministrativeInstruction)
 (slice : JournalFrameOrigins.CoreSlice outer whole outerAfter final frame code after next) :
 outerAfter.inst=owner → CallFrameInstances.codeFrames owner final →
 after.inst=owner ∧ CallFrameInstances.codeFrames owner next := by
 induction slice <;> intro currentInst frames
 case refl => exact ⟨currentInst,frames⟩
 case label source result => exact ⟨currentInst,frame_projection owner result frames⟩
 case «local» => simpa [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames] using frames
 case trans first second ihFirst ihSecond =>
  have middle := ihFirst currentInst frames
  exact ihSecond middle.1 middle.2

/-- A concrete entry observed in an actual parent journal gives all scope-prefix
frame/table invariants; an initially call16-free scope stays free on every real run. -/
theorem scope_run_free (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records root parent)
 (record : JournalFrameOrigins.StepRecord) (member : record∈records) (address arity : Nat)
 (initialStore : StoreRecord) (initialFrame : Frame) (start : List AdministrativeInstruction)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start)
 (located : JournalFrameOrigins.EntryObserved record address arity initialStore initialFrame start)
 (actions : List BrowserAction) (current : BrowserConfig)
 (path : BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ current)
 (free : CollectCallScopes.codeFree start) : CollectCallScopes.codeFree current.code := by
 obtain ⟨pre,post,equal,front,actual,back⟩ := JournalFrameOrigins.split_member b records _ parent journal record member
 have beforeRun := JournalFrameOrigins.to_browser_run b pre _ record.before front
 have afterRun := BrowserRun.tail beforeRun actual
 have rootInstances : ReachableNativeWriters.nativeInstances root.store.funcs RepairedInitialization.inst=true := by
  rw [rootFuncs];exact ReachableNativeWriters.allocated_instances
 have afterFrames := CallFrameInstances.browser_run_frames b
  (pre.map JournalFrameOrigins.StepRecord.action++[record.action]) root record.after afterRun
  RepairedInitialization.inst rootInstances rootFrame rootCode
 obtain ⟨innerCaller,values,embedded⟩ := located
 have projected := slice_result_frames RepairedInitialization.inst record.before.frame record.after.frame innerCaller innerCaller
  record.before.code record.after.code _ _ embedded.2.2.2.2.2 afterFrames.1 afterFrames.2
 have initialFrames : initialFrame.inst=RepairedInitialization.inst ∧
  CallFrameInstances.codeFrames RepairedInitialization.inst start := by
  simpa [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames] using projected.2
 have beforeTables := (StoreTableFrames.browser_run_tables b
  (pre.map JournalFrameOrigins.StepRecord.action) root record.before beforeRun).trans rootTables
 have initialTables : initialStore.tables=RepairedInitialization.allocated.tables := by
  rw [←embedded.2.1];exact beforeTables
 have fixed : initialStore.funcs=RepairedInitialization.allocated.funcs := by
  cases entry with
  | native fixed lookup step shape => exact fixed
 have instances : ReachableNativeWriters.nativeInstances initialStore.funcs RepairedInitialization.inst=true := by
  rw [fixed];exact ReachableNativeWriters.allocated_instances
 apply CollectCallScopes.browser_run_free b actions _ current path
 · intro previous before scopePrefix
   have frames := CallFrameInstances.browser_run_frames b previous _ before scopePrefix RepairedInitialization.inst
    instances initialFrames.1 initialFrames.2
   have tables := StoreTableFrames.browser_run_tables b previous _ before scopePrefix
   exact ⟨frames.1,frames.2,tables.trans initialTables⟩
 · exact free

private theorem body_free (body : Wasm.Expr) (free : NativeCallerGraph.expressionCalls 16 body=false) :
 CollectCallScopes.codeFree (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih =>
  have parts : NativeCallerGraph.instructionCalls 16 first=false ∧ NativeCallerGraph.expressionCalls 16 rest=false := by
   simpa [NativeCallerGraph.expressionCalls] using free
  exact ⟨parts.1,ih parts.2⟩
private theorem calling_address (address : Nat) (owner : Instance) (tf : FunctionType)
 (locals : List ValueType) (body : Wasm.Expr)
 (lookup : RepairedInitialization.allocated.funcs[address]?=some (.funcNative owner tf locals body))
 (calls : NativeCallerGraph.expressionCalls 16 body=true) : address=20 := by
 have numbered : (.funcNative owner tf locals body,address)∈RepairedInitialization.allocated.funcs.zipIdx :=
  List.mk_mem_zipIdx_iff_getElem?.mpr lookup
 have member : address∈NativeCallerGraph.callerAddresses RepairedInitialization.allocated.funcs 16 :=
  List.mem_filterMap.mpr ⟨(.funcNative owner tf locals body,address),numbered,by simp [NativeCallerGraph.nativeCalls,calls]⟩
 rw [NativeCallerGraph.collect_callers] at member
 simpa using member

/-- The same observed native entry of an actual scope containing a direct
call16/invoke16 is20, using every real scope prefix and actual empty tables. -/
theorem scope_caller (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records root parent)
 (record : JournalFrameOrigins.StepRecord) (member : record∈records) (address arity : Nat)
 (initialStore : StoreRecord) (initialFrame : Frame) (start : List AdministrativeInstruction)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start)
 (located : JournalFrameOrigins.EntryObserved record address arity initialStore initialFrame start)
 (actions : List BrowserAction) (current : BrowserConfig)
 (path : BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ current)
 (calls : ¬CollectCallScopes.codeFree current.code) : address=20 := by
 have initialCalls : ¬CollectCallScopes.codeFree start := fun free =>
  calls (scope_run_free b root rootFuncs rootTables rootFrame rootCode records parent journal record member address arity
   initialStore initialFrame start entry located actions current path free)
 cases entry with
 | @native innerCaller values owner tf locals body fixed lookup step shape =>
  have bodyCalls : NativeCallerGraph.expressionCalls 16 body=true := by
   cases computed : NativeCallerGraph.expressionCalls 16 body with
   | true => rfl
   | false =>
    have free : CollectCallScopes.codeFree start := by
     rw [shape];exact ⟨⟨trivial,body_free body computed⟩,trivial⟩
    exact False.elim (initialCalls free)
  have actual : RepairedInitialization.allocated.funcs[address]?=some (.funcNative owner tf locals body) := by
   rw [←fixed];exact lookup
  exact calling_address address owner tf locals body actual bodyCalls

private theorem value_frames (values : List Wasm.Value) :
 CallFrameInstances.codeFrames RepairedInitialization.inst (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem value_free (values : List Wasm.Value) : CollectCallScopes.codeFree (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ⟨rfl,ih⟩

/-- Seeded initial globals/memory are arbitrary: actual fixed funcs/tables and
caller maps suffice to keep an initial non-collect call's enclosing scope free. -/
theorem initial_call_free (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 CollectCallScopes.codeFree current.code := by
 have instances : ReachableNativeWriters.nativeInstances store.funcs RepairedInitialization.inst=true := by
  rw [funcs];exact ReachableNativeWriters.allocated_instances
 have frames : CallFrameInstances.codeFrames RepairedInitialization.inst (vToEList args++[.basic (.call index)]) := by
  have values := value_frames args
  simpa [CallFrameInstances.code_append,CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames] using values
 apply CollectCallScopes.browser_run_free b actions _ current run
 · intro previous before pathBefore
   have fixedFrames := CallFrameInstances.browser_run_frames b previous _ before pathBefore
    RepairedInitialization.inst instances callerInst frames
   have fixedTables := StoreTableFrames.browser_run_tables b previous _ before pathBefore
   exact ⟨fixedFrames.1,fixedFrames.2,fixedTables.trans tables⟩
 · have values := value_free args
   simpa [CollectCallScopes.code_append,CollectCallScopes.codeFree,CollectCallScopes.instructionFree,
    NativeCallerGraph.instructionCalls,other] using values

end SectorLisp.WasmBridge.CollectCallerBridge
#print axioms SectorLisp.WasmBridge.CollectCallerBridge.exports_not_collect
#print axioms SectorLisp.WasmBridge.CollectCallerBridge.export_index_ne
#print axioms SectorLisp.WasmBridge.CollectCallerBridge.slice_result_frames
#print axioms SectorLisp.WasmBridge.CollectCallerBridge.scope_run_free
#print axioms SectorLisp.WasmBridge.CollectCallerBridge.scope_caller
#print axioms SectorLisp.WasmBridge.CollectCallerBridge.initial_call_free
