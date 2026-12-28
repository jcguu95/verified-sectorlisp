import SectorLispWasm.ApplicationEvlisResult
namespace SectorLisp.WasmBridge.ApplicationApplyHistory
open Wasm IrisWasm JournalFrameOrigins
private def tail := toEList ([Wasm.BasicInstruction.setLocal 5]++RepairedReader.applicationCollectCall)
def initialCode : List AdministrativeInstruction := ApplicationEvlisResult.applyCode
private def read4Code (value0 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value0),.basic (.getLocal 4),.basic (.getLocal 2),.basic (.call 19)]++tail)]
private def read2Code (value0 value4 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value0),.basic (.const value4),.basic (.getLocal 2),.basic (.call 19)]++tail)]
private def callCode (value0 value4 value2 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value0),.basic (.const value4),.basic (.const value2),.basic (.call 19)]++tail)]
private def invokeCode (value0 value4 value2 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const value0),.basic (.const value4),.basic (.const value2),.invoke 19]++tail)]
def childFrame (value0 value4 value2 : Wasm.Value) : Frame :=
 {inst:=RepairedInitialization.inst,locs:=[value0,value4,value2]++nZeros [.i32,.i32,.i32,.i32,.i32,.i32,.i32]}
def childBody : List AdministrativeInstruction := [.label 1 [] (toEList EvalCallBody.apply)]
def childCode (value0 value4 value2 : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] (.local 1 (childFrame value0 value4 value2) childBody::tail)]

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


/-- The SAME actual Apply invocation record is embedded at its native leaf. -/
theorem invoke_projection (record : StepRecord) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (value0 value4 value2 : Wasm.Value)
 (projected : JournalScopeHistory.Projection record .internal
  ⟨store,caller,invokeCode value0 value4 value2,world⟩ ⟨store,caller,childCode value0 value4 value2,world⟩) :
 EntryObserved record 19 1 store (childFrame value0 value4 value2) childBody := by
 have source : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) [])
  (vToEList [value0,value4,value2]++[.invoke 19]) (invokeCode value0 value4 value2) :=
  LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) []
   [.basic (.const value0),.basic (.const value4),.basic (.const value2),.invoke 19] _ rfl
   (LfilledInd.lfilledBase [] [.basic (.const value0),.basic (.const value4),.basic (.const value2),.invoke 19] tail rfl)
 have result : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) [])
  [.local 1 (childFrame value0 value4 value2) childBody] (childCode value0 value4 value2) := by
  simpa [childCode] using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) []
   [.local 1 (childFrame value0 value4 value2) childBody] _ rfl
   (LfilledInd.lfilledBase [] [.local 1 (childFrame value0 value4 value2) childBody] tail rfl)
 have located : Embedding record store store world caller caller (vToEList [value0,value4,value2]++[.invoke 19])
  [.local 1 (childFrame value0 value4 value2) childBody] :=
  ⟨projected.1,projected.2.1,projected.2.2.1,projected.2.2.2.1,projected.2.2.2.2.1,
   .trans projected.2.2.2.2.2 (.label source result)⟩
 refine ⟨caller,[value0,value4,value2],?_⟩
 rw [projected.2.2.2.1]
 exact located

/-- A supplied actual Apply suffix to the SAME direct16 must execute its five
read0/read4/read2/call19/invoke19 records. Actual reads supply local presence;
no starting slot/value, record-count or child-success premise is introduced. -/
theorem projected_prefix (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs) (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,frame,initialCode,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value0 value4 value2 first second third fourth fifth rest,
 records=first::second::third::fourth::fifth::rest ∧
 frame.locs[0]?=some value0 ∧ frame.locs[4]?=some value4 ∧ frame.locs[2]?=some value2 ∧
 EntryObserved fifth 19 1 store (childFrame value0 value4 value2) childBody ∧
 JournalScopeHistory.ProjectedRun b [first,second,third,fourth,fifth] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,childCode value0 value4 value2,world⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨store,frame,childCode value0 value4 value2,world⟩ current := by
 obtain ⟨first,rest1,middle1,action1,equal1,actual1,projection1,suffix1⟩ :=
  open_phase b records _ current (.basic (.getLocal 0)) 1 after next
   (by simp [initialCode,ApplicationEvlisResult.applyCode,RepairedReader.applicationApplyCall,toEList,
    firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) run direct
 obtain ⟨value0,found0,rfl,rfl⟩ := CollectorLocalRead.browser_labeled_read 0 b store frame world
  ([.basic (.getLocal 4),.basic (.getLocal 2),.basic (.call 19)]++tail) action1 middle1
   (by simpa only [initialCode,ApplicationEvlisResult.applyCode,RepairedReader.applicationApplyCall,tail,toEList,
     List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using actual1)
 obtain ⟨second,rest2,middle2,action2,equal2,actual2,projection2,suffix2⟩ :=
  open_phase b rest1 _ current (.basic (.getLocal 4)) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix1 direct
 obtain ⟨value4,found4,rfl,rfl⟩ := CollectorLocalRead.browser_labeled_prefixed_read 4 b store frame world
  [.basic (.const value0)] (.basic (.getLocal 2)::.basic (.call 19)::tail) rfl action2 middle2 (by simpa only [List.cons_append,List.nil_append] using actual2)
 obtain ⟨third,rest3,middle3,action3,equal3,actual3,projection3,suffix3⟩ :=
  open_phase b rest2 _ current (.basic (.getLocal 2)) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix2 direct
 obtain ⟨value2,found2,rfl,rfl⟩ := CollectorLocalRead.browser_labeled_prefixed_read 2 b store frame world
  [.basic (.const value0),.basic (.const value4)] (.basic (.call 19)::tail) rfl action3 middle3 actual3
 obtain ⟨fourth,rest4,middle4,action4,equal4,actual4,projection4,suffix4⟩ :=
  open_phase b rest3 _ current (.basic (.call 19)) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix3 direct
 have binding : frame.inst.funcs[19]?=some 19 := by rw [instanceEq];rfl
 obtain ⟨rfl,rfl⟩ := ApplicationCallPhases.resolve_step b store frame world 19 19
  [.basic (.const value0),.basic (.const value4),.basic (.const value2)] tail rfl binding action4 middle4 actual4
 obtain ⟨fifth,rest5,middle5,action5,equal5,actual5,projection5,suffix5⟩ :=
  open_phase b rest4 _ current (.invoke 19) 1 after next
   (by simp [firstInstr,firstInstrInstr,findFirstSome]) (by intro impossible;cases impossible) suffix4 direct
 have lookup : store.funcs[19]?=some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32,.i32] [.i32])
  [.i32,.i32,.i32,.i32,.i32,.i32,.i32] EvalCallBody.apply) := by rw [funcs,ApplicationEvlisHistory.allocated_apply]
 obtain ⟨rfl,rfl⟩ := ApplicationCallPhases.apply_step b store frame world RepairedInitialization.inst
  [.i32,.i32,.i32,.i32,.i32,.i32,.i32] EvalCallBody.apply value0 value4 value2 tail lookup action5 middle5 actual5
 have entry := invoke_projection fifth store frame world value0 value4 value2 projection5
 have one : JournalScopeHistory.ProjectedRun b [first] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,read4Code value0,world⟩ := .tail (.refl _) actual1 projection1
 have two : JournalScopeHistory.ProjectedRun b [first,second] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,read2Code value0 value4,world⟩ := .tail one actual2 projection2
 have three : JournalScopeHistory.ProjectedRun b [first,second,third] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,callCode value0 value4 value2,world⟩ := .tail two actual3 projection3
 have four : JournalScopeHistory.ProjectedRun b [first,second,third,fourth] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,invokeCode value0 value4 value2,world⟩ := .tail three actual4 projection4
 have five : JournalScopeHistory.ProjectedRun b [first,second,third,fourth,fifth] ⟨store,frame,initialCode,world⟩
  ⟨store,frame,childCode value0 value4 value2,world⟩ := .tail four actual5 projection5
 exact ⟨value0,value4,value2,first,second,third,fourth,fifth,rest5,by simp [equal1,equal2,equal3,equal4,equal5],
  found0,found4,found2,entry,five,suffix5⟩
end SectorLisp.WasmBridge.ApplicationApplyHistory
#print axioms SectorLisp.WasmBridge.ApplicationApplyHistory.invoke_projection
#print axioms SectorLisp.WasmBridge.ApplicationApplyHistory.projected_prefix
