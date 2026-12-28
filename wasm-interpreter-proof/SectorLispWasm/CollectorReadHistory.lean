import SectorLispWasm.CollectorLocalRead
import SectorLispWasm.JournalScopeHistory
import SectorLispWasm.ApplicationPreambleHistory
import SectorLispWasm.CollectCallScopes
namespace SectorLisp.WasmBridge.CollectorReadHistory
open Wasm IrisWasm JournalFrameOrigins

def read3Code : List AdministrativeInstruction :=
 [.label 1 [] [.basic (.getLocal 3),.basic (.getLocal 5),.basic (.call 16)]]
def read5Code (value3 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] [.basic (.const value3),.basic (.getLocal 5),.basic (.call 16)]]
def callCode (value3 value5 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] [.basic (.const value3),.basic (.const value5),.basic (.call 16)]]
def invokeCode (value3 value5 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] [.basic (.const value3),.basic (.const value5),.invoke 16]]

/-- The actual local3 step supplies its successful lookup and exact successor. -/
theorem read3_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,read3Code,world⟩ current) :
 ∃ value3, frame.locs[3]?=some value3 ∧ action=.internal ∧
 current=⟨store,frame,read5Code value3,world⟩ := by
 exact CollectorLocalRead.browser_labeled_read 3 b store frame world _ action current actual

/-- The actual local5 read retains the already-read local3 constant. -/
theorem read5_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (value3 : Wasm.Value) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,read5Code value3,world⟩ current) :
 ∃ value5, frame.locs[5]?=some value5 ∧ action=.internal ∧
 current=⟨store,frame,callCode value3 value5,world⟩ := by
 exact CollectorLocalRead.browser_labeled_prefixed_read 5 b store frame world [.basic (.const value3)]
  [.basic (.call 16)] rfl action current actual

/-- The actual initialized direct call resolves to16, preserving both read values.
Qualified uniqueness is restricted to this nongrow/nontrap opcode. -/
theorem resolve_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (instanceEq : frame.inst=RepairedInitialization.inst) (value3 value5 : Wasm.Value)
 (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,callCode value3 value5,world⟩ current) :
 action=.internal ∧ current=⟨store,frame,invokeCode value3 value5,world⟩ := by
 have binding : frame.inst.funcs[16]?=some 16 := by rw [instanceEq];rfl
 have flat := SectorLisp.WasmBridge.reduce_context (Reduce.call (s:=store) binding)
  [.basic (.const value3),.basic (.const value5)] [] rfl
 have known : Reduce store frame (callCode value3 value5) store frame (invokeCode value3 value5) :=
  Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) flat
   (by simp [callCode,lfilled,lfill,constList]) (by simp [invokeCode,lfilled,lfill,constList])
 cases actual with
 | internal actual =>
  rcases IrisWasm.reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · obtain ⟨memory,depth,impossible⟩ := grow
    simp [callCode,firstInstr,firstInstrInstr,findFirstSome] at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    simp [callCode,firstInstr,firstInstrInstr,findFirstSome] at impossible
 | host pending response =>
  have absent : toVal (callCode value3 value5)=none := by
   simp [callCode,toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine]
  rw [absent] at pending
  contradiction

private theorem uncons_nonempty {b : HostBindings} {first : StepRecord} {rest : List StepRecord}
 {initial current : BrowserConfig} (run : JournalScopeHistory.ProjectedRun b (first::rest) initial current) :
 ∃ action middle, BrowserStep b action initial middle ∧
 JournalScopeHistory.Projection first action initial middle ∧
 JournalScopeHistory.ProjectedRun b rest middle current := by
 rcases run.uncons with ⟨impossible,_⟩ | ⟨record,records,middle,action,equal,actual,projected,suffix⟩
 · cases impossible
 · obtain ⟨rfl,rfl⟩ := List.cons.inj equal
   exact ⟨action,middle,actual,projected,suffix⟩

/-- These are the first three actual parent records of the supplied projected
read suffix. Both lookup values, exact read/call history and the remaining run
are conclusions. Locating this suffix in the entire saved application body is
still a separate obligation, not a hidden premise of the completed M5 gate. -/
theorem projected_collect_prefix (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (instanceEq : frame.inst=RepairedInitialization.inst) (first second third : StepRecord)
 (rest : List StepRecord) (current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b (first::second::third::rest) ⟨store,frame,read3Code,world⟩ current) :
 ∃ value3 value5, frame.locs[3]?=some value3 ∧ frame.locs[5]?=some value5 ∧
 JournalScopeHistory.Projection first .internal ⟨store,frame,read3Code,world⟩ ⟨store,frame,read5Code value3,world⟩ ∧
 JournalScopeHistory.Projection second .internal ⟨store,frame,read5Code value3,world⟩ ⟨store,frame,callCode value3 value5,world⟩ ∧
 JournalScopeHistory.Projection third .internal ⟨store,frame,callCode value3 value5,world⟩ ⟨store,frame,invokeCode value3 value5,world⟩ ∧
 JournalScopeHistory.ProjectedRun b [first,second,third] ⟨store,frame,read3Code,world⟩ ⟨store,frame,invokeCode value3 value5,world⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨store,frame,invokeCode value3 value5,world⟩ current := by
 obtain ⟨action3,middle3,actual3,projection3,suffix3⟩ := uncons_nonempty run
 obtain ⟨value3,found3,rfl,rfl⟩ := read3_step b store frame world action3 middle3 actual3
 obtain ⟨action5,middle5,actual5,projection5,suffix5⟩ := uncons_nonempty suffix3
 obtain ⟨value5,found5,rfl,rfl⟩ := read5_step b store frame world value3 action5 middle5 actual5
 obtain ⟨action16,middle16,actual16,projection16,suffix16⟩ := uncons_nonempty suffix5
 obtain ⟨rfl,rfl⟩ := resolve_step b store frame world instanceEq value3 value5 action16 middle16 actual16
 have one : JournalScopeHistory.ProjectedRun b [first] ⟨store,frame,read3Code,world⟩ ⟨store,frame,read5Code value3,world⟩ :=
  .tail (.refl _) actual3 projection3
 have two : JournalScopeHistory.ProjectedRun b [first,second] ⟨store,frame,read3Code,world⟩ ⟨store,frame,callCode value3 value5,world⟩ :=
  .tail one actual5 projection5
 have three : JournalScopeHistory.ProjectedRun b [first,second,third] ⟨store,frame,read3Code,world⟩ ⟨store,frame,invokeCode value3 value5,world⟩ :=
  .tail two actual16 projection16
 exact ⟨value3,value5,found3,found5,projection3,projection5,projection16,three,suffix16⟩

/-- Compose the actual parent projection down to the same local-read leaf,
including arbitrary preceding constants and passive suffix instructions. -/
theorem local_read_leaf (record : StepRecord) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (index : Nat) (value : Wasm.Value) (front tail : List AdministrativeInstruction)
 (constant : constList front=true)
 (projected : JournalScopeHistory.Projection record .internal
  ⟨store,frame,[.label 1 [] (front++ .basic (.getLocal index)::tail)],world⟩
  ⟨store,frame,[.label 1 [] (front++ .basic (.const value)::tail)],world⟩) :
 CoreSlice record.before.frame record.before.code record.after.frame record.after.code
  frame [.basic (.getLocal index)] frame [.basic (.const value)] := by
 have source : LfilledInd 1 (.rec_ [] 1 [] (.base front tail) []) [.basic (.getLocal index)]
  [.label 1 [] (front++ .basic (.getLocal index)::tail)] := by
  simpa [List.append_assoc] using LfilledInd.lfilledRec 0 [] 1 [] (.base front tail) []
   [.basic (.getLocal index)] _ rfl (LfilledInd.lfilledBase front [.basic (.getLocal index)] tail constant)
 have result : LfilledInd 1 (.rec_ [] 1 [] (.base front tail) []) [.basic (.const value)]
  [.label 1 [] (front++ .basic (.const value)::tail)] := by
  simpa [List.append_assoc] using LfilledInd.lfilledRec 0 [] 1 [] (.base front tail) []
   [.basic (.const value)] _ rfl (LfilledInd.lfilledBase front [.basic (.const value)] tail constant)
 exact .trans projected.2.2.2.2.2 (.label source result)

/-- The entire real application suffix before its final collector-read marker.
The only direct calls in this prefix are Evlis17 and Apply19. -/
def waitingPrefix : List AdministrativeInstruction :=
 toEList (RepairedReader.applicationEvlisCall++[.setLocal 4]++
  RepairedReader.applicationApplyCall++[.setLocal 5])
def Waiting (code : List AdministrativeInstruction) : Prop :=
 ∃ front, CollectCallScopes.codeFree front ∧
 code=[.label 1 [] (front++[.basic (.getLocal 3),.basic (.getLocal 5),.basic (.call 16)])]

/-- The actual post-save configuration supplied by M4 has the full waiting
prefix and exact final read marker. This is the base case for the still-open
whole-suffix marker invariant, with no successful child execution assumed. -/
theorem saved_marker_shape (store : StoreRecord) (frame : Frame) (world : HostWorld) (value : Wasm.Value) :
 Waiting (ApplicationPreambleHistory.saved store frame world value).code := by
 refine ⟨waitingPrefix,?_,rfl⟩
 simp [waitingPrefix,RepairedReader.applicationEvlisCall,RepairedReader.applicationApplyCall,
  toEList,CollectCallScopes.codeFree,CollectCallScopes.instructionFree,NativeCallerGraph.instructionCalls]

end SectorLisp.WasmBridge.CollectorReadHistory
#print axioms SectorLisp.WasmBridge.CollectorReadHistory.read3_step
#print axioms SectorLisp.WasmBridge.CollectorReadHistory.read5_step
#print axioms SectorLisp.WasmBridge.CollectorReadHistory.resolve_step
#print axioms SectorLisp.WasmBridge.CollectorReadHistory.projected_collect_prefix
#print axioms SectorLisp.WasmBridge.CollectorReadHistory.local_read_leaf
#print axioms SectorLisp.WasmBridge.CollectorReadHistory.saved_marker_shape
