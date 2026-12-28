import SectorLispWasm.ApplicationCallPhases
import SectorLispWasm.CollectorReadHistory
import SectorLispWasm.EvalBody
namespace SectorLisp.WasmBridge.ApplicationEvlisHistory
open Wasm IrisWasm JournalFrameOrigins

set_option maxRecDepth 100000 in
/-- The actual allocated Evlis17 closure has two inputs and one result. -/
theorem allocated_evlis : RepairedInitialization.allocated.funcs[17]?=
 some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32] [.i32])
  [.i32,.i32,.i32,.i32] EvalBody.evlis) := by decide +kernel
set_option maxRecDepth 100000 in
/-- The actual allocated Apply19 closure has three inputs and one result. -/
theorem allocated_apply : RepairedInitialization.allocated.funcs[19]?=
 some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32,.i32] [.i32])
  [.i32,.i32,.i32,.i32,.i32,.i32,.i32] EvalCallBody.apply) := by decide +kernel

private def tail : List AdministrativeInstruction := toEList RepairedReader.applicationAfterEvlis
def initialCode : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.getLocal 1),.basic (.getLocal 2),.basic (.call 17)]++tail)]
private def read2Code (value1 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value1),.basic (.getLocal 2),.basic (.call 17)]++tail)]
private def callCode (value1 value2 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value1),.basic (.const value2),.basic (.call 17)]++tail)]
private def invokeCode (value1 value2 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value1),.basic (.const value2),.invoke 17]++tail)]
def childFrame (value1 value2 : Wasm.Value) : Frame :=
 {inst:=RepairedInitialization.inst,locs:=[value1,value2]++nZeros [.i32,.i32,.i32,.i32]}
def childBody : List AdministrativeInstruction := [.label 1 [] (toEList EvalBody.evlis)]
def childCode (value1 value2 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] (.local 1 (childFrame value1 value2) childBody::tail)]

private theorem open_phase (b : HostBindings) (records : List StepRecord) (initial current : BrowserConfig)
 (opcode : AdministrativeInstruction) (depth : Nat) (after : Frame) (next : List AdministrativeInstruction)
 (first : firstInstr initial.code=some (opcode,depth)) (other : opcode≠.invoke 16)
 (run : JournalScopeHistory.ProjectedRun b records initial current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ record rest middle action, records=record::rest ∧ BrowserStep b action initial middle ∧
 JournalScopeHistory.Projection record action initial middle ∧
 JournalScopeHistory.ProjectedRun b rest middle current := by
 rcases run.uncons with ⟨_,equal⟩ | result
 · subst current
   obtain ⟨actualDepth,actualFirst⟩ := ApplicationPreambleHistory.direct_first direct
   rw [first] at actualFirst
   have same := (Prod.mk.inj (Option.some.inj actualFirst)).1
   exact False.elim (other same)
 · exact result

/-- This is the SAME fourth parent record of the actual Evlis entry, composed
down to its native invocation leaf. The passive application suffix is retained. -/
theorem invoke_projection (record : StepRecord) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (value1 value2 : Wasm.Value)
 (projected : JournalScopeHistory.Projection record .internal
  ⟨store,caller,invokeCode value1 value2,world⟩ ⟨store,caller,childCode value1 value2,world⟩) :
 EntryObserved record 17 1 store (childFrame value1 value2) childBody := by
 have source : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) [])
  (vToEList [value1,value2]++[.invoke 17]) (invokeCode value1 value2) := by
  exact LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) []
   [.basic (.const value1),.basic (.const value2),.invoke 17] _ rfl
   (LfilledInd.lfilledBase [] [.basic (.const value1),.basic (.const value2),.invoke 17] tail rfl)
 have result : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) [])
  [.local 1 (childFrame value1 value2) childBody] (childCode value1 value2) := by
  simpa [childCode] using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) []
   [.local 1 (childFrame value1 value2) childBody] _ rfl
   (LfilledInd.lfilledBase [] [.local 1 (childFrame value1 value2) childBody] tail rfl)
 have located : Embedding record store store world caller caller (vToEList [value1,value2]++[.invoke 17])
  [.local 1 (childFrame value1 value2) childBody] :=
  ⟨projected.1,projected.2.1,projected.2.2.1,projected.2.2.2.1,projected.2.2.2.2.1,
   .trans projected.2.2.2.2.2 (.label source result)⟩
 refine ⟨caller,[value1,value2],?_⟩
 rw [projected.2.2.2.1]
 exact located

/-- Every supplied actual application suffix reaching a direct collect16 must
execute its real first Evlis entry. Four parent records, both local lookups and
exact prefix/suffix are derived, without a record-count or child-success premise. -/
theorem projected_evlis_prefix (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,frame,initialCode,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value1 value2 first second third fourth rest,
 records=first::second::third::fourth::rest ∧ frame.locs[1]?=some value1 ∧ frame.locs[2]?=some value2 ∧
 EntryObserved fourth 17 1 store (childFrame value1 value2) childBody ∧
 JournalScopeHistory.ProjectedRun b [first,second,third,fourth] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,childCode value1 value2,world⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨store,frame,childCode value1 value2,world⟩ current := by
 obtain ⟨first,rest1,middle1,action1,equal1,actual1,projection1,suffix1⟩ :=
  open_phase b records _ current (.basic (.getLocal 1)) 1 after next
   (by simp [initialCode,firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) run direct
 obtain ⟨value1,found1,rfl,rfl⟩ := CollectorLocalRead.browser_labeled_read 1 b store frame world
  ([.basic (.getLocal 2),.basic (.call 17)]++tail) action1 middle1 (by simpa only [initialCode,List.cons_append,List.nil_append] using actual1)
 obtain ⟨second,rest2,middle2,action2,equal2,actual2,projection2,suffix2⟩ :=
  open_phase b rest1 _ current (.basic (.getLocal 2)) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix1 direct
 obtain ⟨value2,found2,rfl,rfl⟩ := CollectorLocalRead.browser_labeled_prefixed_read 2 b store frame world
  [.basic (.const value1)] (.basic (.call 17)::tail) rfl action2 middle2 actual2
 obtain ⟨third,rest3,middle3,action3,equal3,actual3,projection3,suffix3⟩ :=
  open_phase b rest2 _ current (.basic (.call 17)) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix2 direct
 have binding : frame.inst.funcs[17]?=some 17 := by rw [instanceEq];rfl
 obtain ⟨rfl,rfl⟩ := ApplicationCallPhases.resolve_step b store frame world 17 17
  [.basic (.const value1),.basic (.const value2)] tail rfl binding action3 middle3 actual3
 obtain ⟨fourth,rest4,middle4,action4,equal4,actual4,projection4,suffix4⟩ :=
  open_phase b rest3 _ current (.invoke 17) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix3 direct
 have lookup : store.funcs[17]?=some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32] [.i32])
  [.i32,.i32,.i32,.i32] EvalBody.evlis) := by rw [funcs,allocated_evlis]
 obtain ⟨rfl,rfl⟩ := ApplicationCallPhases.evlis_step b store frame world RepairedInitialization.inst
  [.i32,.i32,.i32,.i32] EvalBody.evlis value1 value2 tail lookup action4 middle4 actual4
 have entry := invoke_projection fourth store frame world value1 value2 projection4
 have one : JournalScopeHistory.ProjectedRun b [first] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,read2Code value1,world⟩ := .tail (.refl _) actual1 projection1
 have two : JournalScopeHistory.ProjectedRun b [first,second] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,callCode value1 value2,world⟩ := .tail one actual2 projection2
 have three : JournalScopeHistory.ProjectedRun b [first,second,third] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,invokeCode value1 value2,world⟩ := .tail two actual3 projection3
 have four : JournalScopeHistory.ProjectedRun b [first,second,third,fourth] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,childCode value1 value2,world⟩ := .tail three actual4 projection4
 exact ⟨value1,value2,first,second,third,fourth,rest4,by simp [equal1,equal2,equal3,equal4],
  found1,found2,entry,four,suffix4⟩

/-- Apply the mandatory Evlis prefix at M4's real saved configuration. No fresh
read start, initial local-slot/value or argument-count premise is introduced. -/
theorem saved_evlis_prefix (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (value : Wasm.Value) (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records (ApplicationPreambleHistory.saved store frame world value) current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value1 value2 first second third fourth rest,
 records=first::second::third::fourth::rest ∧
 EntryObserved fourth 17 1 store (childFrame value1 value2) childBody ∧
 JournalScopeHistory.ProjectedRun b [first,second,third,fourth] (ApplicationPreambleHistory.saved store frame world value)
  ⟨store,setLocalFrame frame 3 value,childCode value1 value2,hitWorld world 4⟩ ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨store,setLocalFrame frame 3 value,childCode value1 value2,hitWorld world 4⟩ current := by
 have same : (setLocalFrame frame 3 value).inst=RepairedInitialization.inst := instanceEq
 obtain ⟨value1,value2,first,second,third,fourth,rest,equal,_,_,entry,phasePrefix,suffix⟩ :=
  projected_evlis_prefix b store (setLocalFrame frame 3 value) (hitWorld world 4) funcs same records current after next run direct
 exact ⟨value1,value2,first,second,third,fourth,rest,equal,entry,phasePrefix,suffix⟩
end SectorLisp.WasmBridge.ApplicationEvlisHistory
#print axioms SectorLisp.WasmBridge.ApplicationEvlisHistory.allocated_evlis
#print axioms SectorLisp.WasmBridge.ApplicationEvlisHistory.allocated_apply
#print axioms SectorLisp.WasmBridge.ApplicationEvlisHistory.invoke_projection
#print axioms SectorLisp.WasmBridge.ApplicationEvlisHistory.projected_evlis_prefix
#print axioms SectorLisp.WasmBridge.ApplicationEvlisHistory.saved_evlis_prefix
