import SectorLispWasm.JournalFrameOrigins
namespace SectorLisp.WasmBridge.JournalScopeHistory
open Wasm JournalFrameOrigins

/-- An actual scope step is located in its specified parent record, with exact
source/result contexts, stores, worlds and action; Core and host steps are kept. -/
def Projection (record : StepRecord) (action : BrowserAction) (before after : BrowserConfig) : Prop :=
 record.action=action ∧ record.before.store=before.store ∧ record.after.store=after.store ∧
 record.before.world=before.world ∧ record.after.world=after.world ∧
 CoreSlice record.before.frame record.before.code record.after.frame record.after.code
  before.frame before.code after.frame after.code

/-- Every scope transition carries the SAME parent record that executed it.
Pure parent context rearrangements may be skipped; the chronological sublist
below prevents inventing or reordering any executed scope step. -/
inductive ProjectedRun (b : HostBindings) : List StepRecord → BrowserConfig → BrowserConfig → Prop where
 | refl (c : BrowserConfig) : ProjectedRun b [] c c
 | tail {records : List StepRecord} {record : StepRecord} {action : BrowserAction} {c d e : BrowserConfig}
   (path : ProjectedRun b records c d) (step : BrowserStep b action d e)
   (projected : Projection record action d e) : ProjectedRun b (records++[record]) c e

theorem ProjectedRun.to_browser_run {b : HostBindings} {records : List StepRecord}
 {initial current : BrowserConfig} (run : ProjectedRun b records initial current) :
 BrowserRun b (records.map StepRecord.action) initial current := by
 induction run with
 | refl c => exact .refl c
 | @tail records record action c d e path step projected ih =>
  have same := projected.1
  simpa [same] using BrowserRun.tail ih step

def NativeOrigin (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction) : Prop :=
 ∃ record address initialStore initialFrame start trace,
 record∈records ∧ StatefulFrameOrigins.NativeEntry table address arity initialStore initialFrame start ∧
 EntryObserved record address arity initialStore initialFrame start ∧
 (record::trace).Sublist records ∧
 ProjectedRun b trace ⟨initialStore,initialFrame,start,record.before.world⟩ ⟨s,frame,code,world⟩

mutual
 def instructionOrigins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
  (s : StoreRecord) (world : HostWorld) : AdministrativeInstruction → Prop
  | .label _ continuation body => codeOrigins b records table s world continuation ∧ codeOrigins b records table s world body
  | .local arity frame body => NativeOrigin b records table s world arity frame body ∧ codeOrigins b records table s world body
  | _ => True
 def codeOrigins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
  (s : StoreRecord) (world : HostWorld) : List AdministrativeInstruction → Prop
  | [] => True
  | first::rest => instructionOrigins b records table s world first ∧ codeOrigins b records table s world rest
end

/-- Journal configurations are a real BrowserRun, with its exact action list. -/
theorem to_browser_run (b : HostBindings) (records : List StepRecord) (root current : BrowserConfig)
 (run : JournalRun b records root current) : BrowserRun b (records.map StepRecord.action) root current := by
 induction run with
 | refl c => exact .refl _
 | tail path step ih => simpa using BrowserRun.tail ih step

/-- A recorded entry step lies at an exact chronological split of the same
configuration journal; both parent prefix and suffix are real executions. -/
theorem split_member (b : HostBindings) (records : List StepRecord) (root current : BrowserConfig)
 (run : JournalRun b records root current) (record : StepRecord) (member : record∈records) :
 ∃ pre post, records=pre++record::post ∧ JournalRun b pre root record.before ∧
 BrowserStep b record.action record.before record.after ∧ JournalRun b post record.after current := by
 induction run with
 | refl c => simp at member
 | @tail past action first middle last path step ih =>
  have split : record∈past ∨ record=⟨action,middle,last⟩ := by simpa using member
  rcases split with previous | equal
  · obtain ⟨pre,post,equal,front,actual,back⟩ := ih previous
    exact ⟨pre,post++[⟨action,middle,last⟩],by simp [equal,List.append_assoc],front,actual,.tail back step⟩
  · subst record
    exact ⟨past,[],rfl,path,step,.refl _⟩

/-- Previously observed entries remain in an extended actual parent journal. -/
theorem origin_extend (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (record : StepRecord) (origin : NativeOrigin b records table s world arity frame code) :
 NativeOrigin b (records++[record]) table s world arity frame code := by
 obtain ⟨observed,address,initialStore,initialFrame,start,trace,member,entry,located,chronology,path⟩ := origin
 exact ⟨observed,address,initialStore,initialFrame,start,trace,List.mem_append.mpr (Or.inl member),entry,located,
  List.sublist_append_of_sublist_left chronology,path⟩
@[simp] theorem code_append (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (left right : List AdministrativeInstruction) :
 codeOrigins b records table s world (left++right) ↔ codeOrigins b records table s world left ∧ codeOrigins b records table s world right := by
 induction left with
 | nil => simp [codeOrigins]
 | cons first rest ih => simp [codeOrigins,ih,and_assoc]

private theorem basic_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (body : Wasm.Expr) : codeOrigins b records table s world (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem const_instruction (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : instructionOrigins b records table s world instruction := by
 cases instruction <;> simp_all [instructionOrigins,isConst]
private theorem const_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (code : List AdministrativeInstruction)
 (constant : constList code=true) : codeOrigins b records table s world code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  exact ⟨const_instruction b records table s world first split.1,ih split.2⟩

private theorem filled_projection (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeOrigins b records table s world whole) : codeOrigins b records table s world code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : codeOrigins b records table s world pre ∧ codeOrigins b records table s world code ∧ codeOrigins b records table s world post := by
      simpa [code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeOrigins b records table s world pre ∧ codeOrigins b records table s world continuation ∧
        codeOrigins b records table s world inner ∧ codeOrigins b records table s world post := by
      simpa [code_append,codeOrigins,instructionOrigins,and_assoc] using safe
    exact ih parts.2.2.1

private theorem plain_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (code : List AdministrativeInstruction) (safe : ActiveStackShape.plain code) :
 codeOrigins b records table s world code := by
 induction code with
 | nil => trivial
 | cons first rest ih => cases first <;> simp_all [ActiveStackShape.plain,codeOrigins,instructionOrigins]

private theorem origin_const_prefix (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (pre code : List AdministrativeInstruction) (constant : constList pre=true) :
 codeOrigins b records table s world (pre++code) ↔ codeOrigins b records table s world code := by
 have safe := const_origins b records table s world pre constant
 simp [code_append,safe]

private theorem shape_plain (code : List AdministrativeInstruction) (safe : ActiveStackShape.plain code) : ActiveStackShape.codeShape code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  cases first <;> simp_all [ActiveStackShape.plain,ActiveStackShape.codeShape,ActiveStackShape.instructionShape]

private theorem shape_const_plain (code : List AdministrativeInstruction) (constant : constList code=true) : ActiveStackShape.plain code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  cases first <;> simp_all [isConst,ActiveStackShape.plain]
private theorem shape_const (code : List AdministrativeInstruction) (constant : constList code=true) : ActiveStackShape.codeShape code :=
 shape_plain code (shape_const_plain code constant)

private theorem shape_const_prefix (pre code : List AdministrativeInstruction) (constant : constList pre=true) :
 ActiveStackShape.codeShape (pre++code) ↔ ActiveStackShape.codeShape code := by
 have safe := shape_const pre constant
 simp [ActiveStackShape.code_append,constant,safe]
private theorem filled_shape {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : ActiveStackShape.codeShape whole) : ActiveStackShape.codeShape code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have part : ActiveStackShape.codeShape (code++post) := by
   simpa only [List.append_assoc,shape_const_prefix pre (code++post) constant] using safe
  exact ((ActiveStackShape.code_append code post).mp part).1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have prefixed : ActiveStackShape.codeShape (pre++([.label arity continuation inner]++post)) := by
   simpa only [List.append_assoc] using safe
  have part : ActiveStackShape.codeShape (.label arity continuation inner::post) := by
   simpa only [List.singleton_append] using (shape_const_prefix pre _ constant).mp prefixed
  exact ih part.1.2

private theorem filled_replace (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : ActiveStackShape.codeShape whole) (nonconstant : constList code=false)
 {next final : List AdministrativeInstruction} (refilled : LfilledInd depth hole next final)
 (nextSafe : codeOrigins b records table s world next) : codeOrigins b records table s world final := by
 induction filled generalizing next final with
 | lfilledBase pre code post constant =>
  have part : ActiveStackShape.codeShape (code++post) := by
   simpa only [List.append_assoc,shape_const_prefix pre (code++post) constant] using safe
  have passive : ActiveStackShape.plain post := by simpa [nonconstant] using ((ActiveStackShape.code_append code post).mp part).2
  cases refilled
  rw [List.append_assoc]
  apply (origin_const_prefix b records table s world _ _ constant).mpr
  exact (code_append b records table s world _ _).mpr ⟨nextSafe,plain_origins b records table s world _ passive⟩
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have prefixed : ActiveStackShape.codeShape (pre++([.label arity continuation inner]++post)) := by
   simpa only [List.append_assoc] using safe
  have part : ActiveStackShape.codeShape (.label arity continuation inner::post) := by
   simpa only [List.singleton_append] using (shape_const_prefix pre _ constant).mp prefixed
  have parts : ActiveStackShape.plain continuation ∧ ActiveStackShape.codeShape inner ∧ ActiveStackShape.plain post := by
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst,and_assoc] using part
  cases refilled with
  | lfilledRec depth pre arity continuation hole post next innerNext constant refilled =>
   have innerSafe := ih parts.2.1 nonconstant refilled nextSafe
   rw [List.append_assoc]
   apply (origin_const_prefix b records table s world _ _ constant).mpr
   have continueSafe := plain_origins b records table s world _ parts.1
   have postSafe := plain_origins b records table s world _ parts.2.2
   simpa [List.singleton_append,codeOrigins,instructionOrigins] using And.intro (And.intro continueSafe innerSafe) postSafe

/-- Pure reductions preserve histories at the same store/world; discarded
local scopes do not reappear in continuations or returned values. -/
theorem simple_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (code next : List AdministrativeInstruction)
 (step : ReduceSimple code next) (safe : codeOrigins b records table s world code) : codeOrigins b records table s world next := by
 cases step <;> simp_all [codeOrigins,instructionOrigins,code_append]
 all_goals apply const_origins <;> assumption


mutual
 private theorem instruction_extend (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
  (s : StoreRecord) (world : HostWorld) (record : StepRecord) (instruction : AdministrativeInstruction)
  (safe : instructionOrigins b records table s world instruction) :
  instructionOrigins b (records++[record]) table s world instruction := by
  cases instruction with
  | label arity continuation body => exact ⟨code_extend b records table s world record continuation safe.1,code_extend b records table s world record body safe.2⟩
  | «local» arity frame body => exact ⟨origin_extend b records table s world arity frame body record safe.1,code_extend b records table s world record body safe.2⟩
  | _ => trivial
 private theorem code_extend (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
  (s : StoreRecord) (world : HostWorld) (record : StepRecord) (code : List AdministrativeInstruction)
  (safe : codeOrigins b records table s world code) : codeOrigins b (records++[record]) table s world code := by
  cases code with
  | nil => trivial
  | cons first rest => exact ⟨instruction_extend b records table s world record first safe.1,code_extend b records table s world record rest safe.2⟩
end
private theorem embedding_label (record : StepRecord) (s out : StoreRecord) (world : HostWorld)
 (frame after : Frame) {depth : Nat} {hole : Lholed} {code whole next final : List AdministrativeInstruction}
 (source : LfilledInd depth hole code whole) (result : LfilledInd depth hole next final)
 (embedded : Embedding record s out world frame after whole final) : Embedding record s out world frame after code next :=
 ⟨embedded.1,embedded.2.1,embedded.2.2.1,embedded.2.2.2.1,embedded.2.2.2.2.1,.trans embedded.2.2.2.2.2 (.label source result)⟩
private theorem embedding_local (record : StepRecord) (s out : StoreRecord) (world : HostWorld)
 (arity : Nat) (frame after caller : Frame) (code next : List AdministrativeInstruction)
 (embedded : Embedding record s out world caller caller [.local arity frame code] [.local arity after next]) :
 Embedding record s out world frame after code next :=
 ⟨embedded.1,embedded.2.1,embedded.2.2.1,embedded.2.2.2.1,embedded.2.2.2.2.1,.trans embedded.2.2.2.2.2 .local⟩
private theorem origin_core (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s out : StoreRecord) (world : HostWorld) (arity : Nat) (frame after : Frame)
 (code next : List AdministrativeInstruction) (record : StepRecord)
 (origin : NativeOrigin b records table s world arity frame code) (step : Reduce s frame code out after next)
 (embedded : Embedding record s out world frame after code next) :
 NativeOrigin b (records++[record]) table out world arity after next := by
 obtain ⟨observed,address,initialStore,initialFrame,start,trace,member,entry,located,chronology,path⟩ := origin
 refine ⟨observed,address,initialStore,initialFrame,start,trace++[record],List.mem_append.mpr (.inl member),entry,located,?_,?_⟩
 · simpa using chronology.append_right [record]
 · exact .tail path (.internal step) embedded

/-- Every native invocation is located inside the actual parent record's source
and result Core contexts; all surviving scopes end at its actual store/world. -/
theorem reduce_origins (b : HostBindings) (s out : StoreRecord) (frame after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s frame code out after next) :
 ∀ records table world record, s.funcs=table → Embedding record s out world frame after code next → ActiveStackShape.codeShape code →
 codeOrigins b records table s world code → codeOrigins b (records++[record]) table out world next := by
 induction step <;> intro records table world record fixed embedded shape safe
 case simple step => exact simple_origins b (records++[record]) table _ world _ _ step (code_extend b records table _ world record _ safe)
 all_goals try simp_all [codeOrigins,instructionOrigins,code_append,basic_origins]
 all_goals try (apply const_origins; assumption)
 case invokeNative address cl t1s t2s ts body ves vcs n m k zs store caller created actual lookup closure values vn tk nt mt zero frameInst frameLocs =>
  have actualLookup : store.funcs[address]?=some (.funcNative actual (.tf t1s t2s) ts body) := by rw [fixed];exact lookup
  have actualCall : Reduce store caller (vToEList vcs++[.invoke address]) store caller
   [.local m created [.label m [] (toEList body)]] :=
   .invokeNative (.funcNative actual (.tf t1s t2s) ts body) t1s ts vcs n k zs actual actualLookup rfl rfl vn tk nt mt zero frameInst frameLocs
  have located : EntryObserved record address m store created [.label m [] (toEList body)] := by
   refine ⟨caller,vcs,?_⟩
   rw [embedded.2.2.2.1]
   exact embedded
  exact ⟨record,address,store,created,[.label m [] (toEList body)],[],by simp,StatefulFrameOrigins.NativeEntry.native fixed actualLookup actualCall rfl,located,by simp,by
   rw [embedded.2.2.2.1];exact .refl _⟩
 case label store frame inner whole nextStore nextFrame next final depth hole step filled refilled ih =>
  have source := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  have result := (lfilled_Ind_Equivalent _ _ _ _).mp refilled
  have innerSafe := filled_projection b records table store world source safe
  have innerShape := filled_shape source shape
  have innerEmbedding := embedding_label record store nextStore world frame nextFrame source result embedded
  have nextSafe := ih records table world record rfl innerEmbedding innerShape innerSafe
  exact filled_replace b (records++[record]) table nextStore world source shape (ActiveStackShape.reduce_nonconstant _ _ _ _ _ _ step) result nextSafe
 case «local» store frame inner nextStore nextFrame next arity caller step ih =>
  have innerShape : ActiveStackShape.codeShape inner := by
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst] using shape
  have innerEmbedding := embedding_local record store nextStore world arity frame nextFrame caller inner next embedded
  exact ⟨origin_core b records table _ _ world _ _ _ _ _ record safe.1 step innerEmbedding,ih records table world record rfl innerEmbedding innerShape safe.2⟩

private theorem value_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (values : List Wasm.Value) : codeOrigins b records table s world (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem origin_value_prefix (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 codeOrigins b records table s world (vToEList values++code) ↔ codeOrigins b records table s world code :=
 origin_const_prefix b records table s world _ _ (v_to_e_is_const_list values)
private theorem shape_value_prefix (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 ActiveStackShape.codeShape (vToEList values++code) ↔ ActiveStackShape.codeShape code :=
 shape_const_prefix _ _ (v_to_e_is_const_list values)

private theorem origin_host (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (arity : Nat) (action : BrowserAction) (c d : BrowserConfig) (record : StepRecord)
 (origin : NativeOrigin b records table c.store c.world arity c.frame c.code) (step : BrowserStep b action c d)
 (projected : Projection record action c d) :
 NativeOrigin b (records++[record]) table d.store d.world arity d.frame d.code := by
 obtain ⟨observed,address,initialStore,initialFrame,start,trace,member,entry,located,chronology,path⟩ := origin
 refine ⟨observed,address,initialStore,initialFrame,start,trace++[record],List.mem_append.mpr (.inl member),entry,located,?_,.tail path step projected⟩
 simpa using chronology.append_right [record]

private theorem projection_slice (record : StepRecord) (action : BrowserAction)
 (s out : StoreRecord) (world afterWorld : HostWorld) (outer outerAfter frame after : Frame)
 (whole final code next : List AdministrativeInstruction)
 (projected : Projection record action ⟨s,outer,whole,world⟩ ⟨out,outerAfter,final,afterWorld⟩)
 (slice : CoreSlice outer whole outerAfter final frame code after next) :
 Projection record action ⟨s,frame,code,world⟩ ⟨out,after,next,afterWorld⟩ :=
 ⟨projected.1,projected.2.1,projected.2.2.1,projected.2.2.2.1,projected.2.2.2.2.1,.trans projected.2.2.2.2.2 slice⟩

private theorem llfill_label_slice (frame : Frame) (pre : List Wasm.Value) (arity : Nat)
 (continuation : List AdministrativeInstruction) (hole : IrisWasm.Llholed) (post code next : List AdministrativeInstruction) :
 CoreSlice frame (IrisWasm.llfill (.label pre arity continuation hole post) code)
  frame (IrisWasm.llfill (.label pre arity continuation hole post) next)
  frame (IrisWasm.llfill hole code) frame (IrisWasm.llfill hole next) := by
 apply CoreSlice.label (depth:=1) (hole:=.rec_ (vToEList pre) arity continuation (.base [] []) post)
 · have inner : LfilledInd 0 (.base [] []) (IrisWasm.llfill hole code) (IrisWasm.llfill hole code) := by
    simpa using (LfilledInd.lfilledBase [] (IrisWasm.llfill hole code) [] rfl)
   simpa [IrisWasm.llfill] using (LfilledInd.lfilledRec 0 (vToEList pre) arity continuation (.base [] []) post
    (IrisWasm.llfill hole code) (IrisWasm.llfill hole code) (v_to_e_is_const_list pre) inner)
 · have inner : LfilledInd 0 (.base [] []) (IrisWasm.llfill hole next) (IrisWasm.llfill hole next) := by
    simpa using (LfilledInd.lfilledBase [] (IrisWasm.llfill hole next) [] rfl)
   simpa [IrisWasm.llfill] using (LfilledInd.lfilledRec 0 (vToEList pre) arity continuation (.base [] []) post
    (IrisWasm.llfill hole next) (IrisWasm.llfill hole next) (v_to_e_is_const_list pre) inner)

private theorem llfill_local_slice (caller frame : Frame) (pre : List Wasm.Value) (arity : Nat)
 (hole : IrisWasm.Llholed) (post code next : List AdministrativeInstruction) :
 CoreSlice caller (IrisWasm.llfill (.local pre arity frame hole post) code)
  caller (IrisWasm.llfill (.local pre arity frame hole post) next)
  frame (IrisWasm.llfill hole code) frame (IrisWasm.llfill hole next) := by
 apply CoreSlice.trans (middle:=caller) (middleAfter:=caller)
  (middleCode:=[.local arity frame (IrisWasm.llfill hole code)])
  (middleNext:=[.local arity frame (IrisWasm.llfill hole next)])
 · apply CoreSlice.label (depth:=0) (hole:=.base (vToEList pre) post)
   · simpa [IrisWasm.llfill] using (LfilledInd.lfilledBase (vToEList pre)
      [.local arity frame (IrisWasm.llfill hole code)] post (v_to_e_is_const_list pre))
   · simpa [IrisWasm.llfill] using (LfilledInd.lfilledBase (vToEList pre)
      [.local arity frame (IrisWasm.llfill hole next)] post (v_to_e_is_const_list pre))
 · exact .local

private theorem llfill_host_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (tf : FunctionType) (index : Nat) (args : List Wasm.Value) (s : StoreRecord) (world : HostWorld)
 (reply : HostReply) (response : BrowserResponse b tf index args s world reply) (hole : IrisWasm.Llholed) (record : StepRecord)
 (caller : Frame)
 (projected : Projection record (.host tf index args reply.store reply.values)
  ⟨s,caller,IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args],world⟩
  ⟨reply.store,caller,IrisWasm.llfill hole (vToEList reply.values),reply.world⟩)
 (shape : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]))
 (safe : codeOrigins b records table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])) :
 codeOrigins b (records++[record]) table reply.store reply.world (IrisWasm.llfill hole (vToEList reply.values)) := by
 induction hole generalizing caller with
 | base pre post =>
  have part : ActiveStackShape.codeShape ([.callHost tf (.hostfuncidx index) args]++post) := by
   simpa only [IrisWasm.llfill,List.append_assoc,shape_value_prefix] using shape
  have passive : ActiveStackShape.plain post := by
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst] using part
  simp only [IrisWasm.llfill,List.append_assoc,origin_value_prefix]
  exact plain_origins b (records++[record]) table _ _ _ passive
 | label pre arity continuation hole post ih =>
  simp only [IrisWasm.llfill,shape_value_prefix] at shape
  simp only [IrisWasm.llfill,origin_value_prefix] at safe ⊢
  have shapeParts : ActiveStackShape.plain continuation ∧
   ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ ActiveStackShape.plain post := by
   simpa [IrisWasm.llfill,shape_value_prefix,ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst,and_assoc] using shape
  have originParts : codeOrigins b records table s world continuation ∧
   codeOrigins b records table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ codeOrigins b records table s world post := by
   simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using safe
  have innerProjection := projection_slice record _ s reply.store world reply.world caller caller caller caller _ _ _ _ projected
   (llfill_label_slice caller pre arity continuation hole post _ _)
  have inner := ih caller innerProjection shapeParts.2.1 originParts.2.1
  have continueSafe := plain_origins b (records++[record]) table reply.store reply.world _ shapeParts.1
  have postSafe := plain_origins b (records++[record]) table reply.store reply.world _ shapeParts.2.2
  simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using
   And.intro continueSafe (And.intro inner postSafe)
 | «local» pre arity frame hole post ih =>
  simp only [IrisWasm.llfill,shape_value_prefix] at shape
  simp only [IrisWasm.llfill,origin_value_prefix] at safe ⊢
  have shapeParts : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ ActiveStackShape.plain post := by
   simpa [IrisWasm.llfill,shape_value_prefix,ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst] using shape
  have originParts : NativeOrigin b records table s world arity frame (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧
   codeOrigins b records table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ codeOrigins b records table s world post := by
   simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using safe
  have pending : IrisWasm.toVal (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])=
   some (.callHostV tf (.hostfuncidx index) args hole) := by
   simpa only [IrisWasm.ofVal] using (IrisWasm.to_of_val (.callHostV tf (.hostfuncidx index) args hole))
  have actualStep : BrowserStep b (.host tf index args reply.store reply.values)
   ⟨s,frame,IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args],world⟩
   ⟨reply.store,frame,IrisWasm.llfill hole (vToEList reply.values),reply.world⟩ := .host pending response
  have innerProjection := projection_slice record _ s reply.store world reply.world caller caller frame frame _ _ _ _ projected
   (llfill_local_slice caller frame pre arity hole post _ _)
  have nextOrigin := origin_host b records table arity _ _ _ record originParts.1 actualStep innerProjection
  have inner := ih frame innerProjection shapeParts.1 originParts.2.1
  have postSafe := plain_origins b (records++[record]) table reply.store reply.world _ shapeParts.2
  simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using
   And.intro nextOrigin (And.intro inner postSafe)

/-- Every actual Core/typed host step extends the parent journal while updating
all scope histories to the same actual output configuration. -/
theorem browser_step_origins (b : HostBindings) (action : BrowserAction) (c d : BrowserConfig)
 (step : BrowserStep b action c d) (records : List StepRecord) (table : List FunctionClosure)
 (fixed : c.store.funcs=table) (shape : ActiveStackShape.codeShape c.code)
 (safe : codeOrigins b records table c.store c.world c.code) :
 codeOrigins b (records++[⟨action,c,d⟩]) table d.store d.world d.code := by
 cases step with
 | internal native =>
  exact reduce_origins b _ _ _ _ _ _ native records table _ _ fixed
   ⟨rfl,rfl,rfl,rfl,rfl,.refl _ _ _ _⟩ shape safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
   IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
  have fullShape : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by rw [source];exact shape
  have full : codeOrigins b records table store world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by rw [source];exact safe
  exact llfill_host_origins b records table tf index args store world reply response hole
   ⟨.host tf index args reply.store reply.values,⟨store,frame,code,world⟩,
    ⟨reply.store,frame,IrisWasm.llfill hole (vToEList reply.values),reply.world⟩⟩ frame
   ⟨rfl,rfl,rfl,rfl,rfl,by rw [← source];exact .refl _ _ _ _⟩ fullShape full

/-- Every real finite run yields one actual configuration journal with the
same actions and endpoint; every active native origin refers to that journal. -/
theorem browser_run_origins (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 ∀ table, initial.store.funcs=table → ActiveStackShape.codeShape initial.code →
 codeOrigins b [] table initial.store initial.world initial.code →
 ∃ records, JournalRun b records initial final ∧ records.map StepRecord.action=actions ∧
 codeOrigins b records table final.store final.world final.code := by
 induction run with
 | refl c => intro table fixed shape safe;exact ⟨[],.refl _,rfl,safe⟩
 | @tail acts action c d e path step ih =>
  intro table fixed shape safe
  obtain ⟨records,journal,actionsEqual,current⟩ := ih table fixed shape safe
  have currentShape := ActiveStackShape.browser_run_shape b acts c d path shape
  have same := StoreFunctionFrames.browser_run_funcs b acts c d path
  have next := browser_step_origins b action d e step records table (same.trans fixed) currentShape current
  exact ⟨records++[⟨action,d,e⟩],.tail journal step,by simp [actionsEqual],next⟩

/-- Every actual initialized-call prefix has a concrete configuration journal
whose surviving native scopes have historical invocation source/result slices
and fully correlated store/world scope BrowserRun histories. -/
theorem initialized_run_origins (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 ∃ records, JournalRun b records
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current ∧
 records.map StepRecord.action=actions ∧
 codeOrigins b records RepairedInitialization.allocated.funcs current.store current.world current.code := by
 apply browser_run_origins b actions _ current run
 · exact (RepairedReader.BrowserWarmup.restored_state options).funcs
 · apply (shape_value_prefix args _).mpr
   simp [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst]
 · apply (origin_value_prefix _ _ _ _ _ args _).mpr
   simp [codeOrigins,instructionOrigins]

/-- The very entry carried by a stateful scope occurs at an exact chronological
split of the same actual parent configuration journal, retaining its real
invocation slice and both parent prefix/suffix executions. -/
theorem origin_parent_split (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (root current : BrowserConfig) (journal : JournalRun b records root current)
 (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (origin : NativeOrigin b records table current.store current.world arity frame code) :
 ∃ record pre post address initialStore initialFrame start,
 records=pre++record::post ∧ JournalRun b pre root record.before ∧
 BrowserStep b record.action record.before record.after ∧ JournalRun b post record.after current ∧
 StatefulFrameOrigins.NativeEntry table address arity initialStore initialFrame start ∧
 EntryObserved record address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩
  ⟨current.store,frame,code,current.world⟩) := by
 obtain ⟨record,address,initialStore,initialFrame,start,trace,member,entry,located,_,path⟩ := origin
 obtain ⟨pre,post,equal,front,step,back⟩ := split_member b records root current journal record member
 exact ⟨record,pre,post,address,initialStore,initialFrame,start,equal,front,step,back,entry,located,trace.map StepRecord.action,path.to_browser_run⟩


/-- Origins hold for every specified real configuration journal itself, so the
historical entry proof cannot choose another branch with the same actions/end. -/
theorem journal_run_origins (b : HostBindings) (records : List StepRecord)
 (initial final : BrowserConfig) (run : JournalRun b records initial final) :
 ∀ table, initial.store.funcs=table → ActiveStackShape.codeShape initial.code →
 codeOrigins b [] table initial.store initial.world initial.code → codeOrigins b records table final.store final.world final.code := by
 induction run with
 | refl c => intro table fixed shape safe;exact safe
 | @tail past action c d e path step ih =>
  intro table fixed shape safe
  have actual := to_browser_run b past c d path
  have currentShape := ActiveStackShape.browser_run_shape b (past.map StepRecord.action) c d actual shape
  have same := StoreFunctionFrames.browser_run_funcs b (past.map StepRecord.action) c d actual
  exact browser_step_origins b action d e step past table (same.trans fixed) currentShape (ih table fixed shape safe)

/-- Every specified initialized-call configuration journal has historical
entry slices for all surviving local frames, with no alternate-parent choice. -/
theorem initialized_journal_origins (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (records : List StepRecord) (current : BrowserConfig)
 (run : JournalRun b records
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 codeOrigins b records RepairedInitialization.allocated.funcs current.store current.world current.code := by
 apply journal_run_origins b records _ current run
 · exact (RepairedReader.BrowserWarmup.restored_state options).funcs
 · apply (shape_value_prefix args _).mpr
   simp [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst]
 · apply (origin_value_prefix _ _ _ _ _ args _).mpr
   simp [codeOrigins,instructionOrigins]


/-- Split the supplied real projected history at its first executed parent record. -/
theorem ProjectedRun.uncons {b : HostBindings} {records : List StepRecord}
 {initial current : BrowserConfig} (run : ProjectedRun b records initial current) :
 (records=[] ∧ initial=current) ∨ ∃ first rest middle action,
 records=first::rest ∧ BrowserStep b action initial middle ∧
 Projection first action initial middle ∧ ProjectedRun b rest middle current := by
 induction run with
 | refl c => exact .inl ⟨rfl,rfl⟩
 | @tail records record action c d e path actual projected ih =>
  rcases ih with ⟨rfl,rfl⟩ | ⟨first,rest,middle,firstAction,equal,step,location,back⟩
  · exact .inr ⟨record,[],e,action,rfl,actual,projected,.refl e⟩
  · exact .inr ⟨first,rest++[record],middle,firstAction,by simp [equal],step,location,.tail back actual projected⟩

/-- The same source/result slice projects stronger origins into its exact inner scope. -/
theorem slice_source_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld)
 {outer outerAfter frame after : Frame} {whole final code next : List AdministrativeInstruction}
 (slice : CoreSlice outer whole outerAfter final frame code after next) :
 codeOrigins b records table s world whole → codeOrigins b records table s world code := by
 induction slice with
 | refl frame after code next => exact id
 | label filled refilled => exact filled_projection b records table s world filled
 | «local» => intro safe; exact safe.1.2
 | trans first second ihFirst ihSecond => exact fun safe => ihSecond (ihFirst safe)

end SectorLisp.WasmBridge.JournalScopeHistory
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.to_browser_run
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.split_member
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.origin_extend

#print axioms SectorLisp.WasmBridge.JournalScopeHistory.code_append
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.simple_origins
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.reduce_origins

#print axioms SectorLisp.WasmBridge.JournalScopeHistory.browser_step_origins
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.browser_run_origins
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.initialized_run_origins
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.origin_parent_split

#print axioms SectorLisp.WasmBridge.JournalScopeHistory.journal_run_origins
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.initialized_journal_origins

#print axioms SectorLisp.WasmBridge.JournalScopeHistory.ProjectedRun.to_browser_run
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.ProjectedRun.uncons
#print axioms SectorLisp.WasmBridge.JournalScopeHistory.slice_source_origins
