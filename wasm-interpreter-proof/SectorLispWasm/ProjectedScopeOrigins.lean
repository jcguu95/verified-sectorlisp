import SectorLispWasm.JournalScopeHistory
namespace SectorLisp.WasmBridge.ProjectedScopeOrigins
open Wasm JournalFrameOrigins

private theorem basic_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (body : Wasm.Expr) : JournalScopeHistory.codeOrigins b records table s world (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem const_instruction (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : JournalScopeHistory.instructionOrigins b records table s world instruction := by
 cases instruction <;> simp_all [JournalScopeHistory.instructionOrigins,isConst]
private theorem const_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (code : List AdministrativeInstruction)
 (constant : constList code=true) : JournalScopeHistory.codeOrigins b records table s world code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  exact ⟨const_instruction b records table s world first split.1,ih split.2⟩

private theorem plain_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (code : List AdministrativeInstruction) (safe : ActiveStackShape.plain code) :
 JournalScopeHistory.codeOrigins b records table s world code := by
 induction code with
 | nil => trivial
 | cons first rest ih => cases first <;> simp_all [ActiveStackShape.plain,JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins]

private theorem origin_const_prefix (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (pre code : List AdministrativeInstruction) (constant : constList pre=true) :
 JournalScopeHistory.codeOrigins b records table s world (pre++code) ↔ JournalScopeHistory.codeOrigins b records table s world code := by
 have safe := const_origins b records table s world pre constant
 simp [JournalScopeHistory.code_append,safe]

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
private theorem value_origins (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (values : List Wasm.Value) : JournalScopeHistory.codeOrigins b records table s world (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem origin_value_prefix (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 JournalScopeHistory.codeOrigins b records table s world (vToEList values++code) ↔ JournalScopeHistory.codeOrigins b records table s world code :=
 origin_const_prefix b records table s world _ _ (v_to_e_is_const_list values)
private theorem shape_value_prefix (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 ActiveStackShape.codeShape (vToEList values++code) ↔ ActiveStackShape.codeShape code :=
 shape_const_prefix _ _ (v_to_e_is_const_list values)

private theorem origin_host (b : HostBindings) (records : List StepRecord) (table : List FunctionClosure)
 (arity : Nat) (action : BrowserAction) (c d : BrowserConfig) (record : StepRecord)
 (origin : JournalScopeHistory.NativeOrigin b records table c.store c.world arity c.frame c.code) (step : BrowserStep b action c d)
 (projected : JournalScopeHistory.Projection record action c d) :
 JournalScopeHistory.NativeOrigin b (records++[record]) table d.store d.world arity d.frame d.code := by
 obtain ⟨observed,address,initialStore,initialFrame,start,trace,member,entry,located,chronology,path⟩ := origin
 refine ⟨observed,address,initialStore,initialFrame,start,trace++[record],List.mem_append.mpr (.inl member),entry,located,?_,.tail path step projected⟩
 simpa using chronology.append_right [record]

private theorem projection_slice (record : StepRecord) (action : BrowserAction)
 (s out : StoreRecord) (world afterWorld : HostWorld) (outer outerAfter frame after : Frame)
 (whole final code next : List AdministrativeInstruction)
 (projected : JournalScopeHistory.Projection record action ⟨s,outer,whole,world⟩ ⟨out,outerAfter,final,afterWorld⟩)
 (slice : CoreSlice outer whole outerAfter final frame code after next) :
 JournalScopeHistory.Projection record action ⟨s,frame,code,world⟩ ⟨out,after,next,afterWorld⟩ :=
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
 (projected : JournalScopeHistory.Projection record (.host tf index args reply.store reply.values)
  ⟨s,caller,IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args],world⟩
  ⟨reply.store,caller,IrisWasm.llfill hole (vToEList reply.values),reply.world⟩)
 (shape : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]))
 (safe : JournalScopeHistory.codeOrigins b records table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])) :
 JournalScopeHistory.codeOrigins b (records++[record]) table reply.store reply.world (IrisWasm.llfill hole (vToEList reply.values)) := by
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
  have originParts : JournalScopeHistory.codeOrigins b records table s world continuation ∧
   JournalScopeHistory.codeOrigins b records table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ JournalScopeHistory.codeOrigins b records table s world post := by
   simpa [IrisWasm.llfill,origin_value_prefix,JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins,and_assoc] using safe
  have innerProjection := projection_slice record _ s reply.store world reply.world caller caller caller caller _ _ _ _ projected
   (llfill_label_slice caller pre arity continuation hole post _ _)
  have inner := ih caller innerProjection shapeParts.2.1 originParts.2.1
  have continueSafe := plain_origins b (records++[record]) table reply.store reply.world _ shapeParts.1
  have postSafe := plain_origins b (records++[record]) table reply.store reply.world _ shapeParts.2.2
  simpa [IrisWasm.llfill,origin_value_prefix,JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins,and_assoc] using
   And.intro continueSafe (And.intro inner postSafe)
 | «local» pre arity frame hole post ih =>
  simp only [IrisWasm.llfill,shape_value_prefix] at shape
  simp only [IrisWasm.llfill,origin_value_prefix] at safe ⊢
  have shapeParts : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ ActiveStackShape.plain post := by
   simpa [IrisWasm.llfill,shape_value_prefix,ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst] using shape
  have originParts : JournalScopeHistory.NativeOrigin b records table s world arity frame (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧
   JournalScopeHistory.codeOrigins b records table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ JournalScopeHistory.codeOrigins b records table s world post := by
   simpa [IrisWasm.llfill,origin_value_prefix,JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins,and_assoc] using safe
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
  simpa [IrisWasm.llfill,origin_value_prefix,JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins,and_assoc] using
   And.intro nextOrigin (And.intro inner postSafe)

/-- Every actual scope step carries its SAME original parent record into all
surviving child origins, including typed hosts through their exact LLfill context. -/
theorem step_origins (b : HostBindings) (action : BrowserAction) (c d : BrowserConfig)
 (actual : BrowserStep b action c d) (records : List StepRecord) (table : List FunctionClosure) (record : StepRecord)
 (fixed : c.store.funcs=table) (shape : ActiveStackShape.codeShape c.code)
 (safe : JournalScopeHistory.codeOrigins b records table c.store c.world c.code)
 (projected : JournalScopeHistory.Projection record action c d) :
 JournalScopeHistory.codeOrigins b (records++[record]) table d.store d.world d.code := by
 cases actual with
 | internal native =>
  exact JournalScopeHistory.reduce_origins b _ _ _ _ _ _ native records table _ record fixed projected shape safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code := IrisWasm.of_to_val _ _ pending
  have fullShape : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by
   rw [source];exact shape
  have full : JournalScopeHistory.codeOrigins b records table store world
   (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by rw [source];exact safe
  exact llfill_host_origins b records table tf index args store world reply response hole record frame
   (by simpa only [source] using projected) fullShape full

/-- All active child histories refer to exactly the supplied projected parent
records. No new journal with merely matching actions or endpoint is constructed. -/
theorem run_origins (b : HostBindings) (records : List StepRecord) (initial current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b records initial current) :
 ∀ table, initial.store.funcs=table → ActiveStackShape.codeShape initial.code →
 JournalScopeHistory.codeOrigins b [] table initial.store initial.world initial.code →
 JournalScopeHistory.codeOrigins b records table current.store current.world current.code := by
 induction run with
 | refl c => intro table fixed shape safe;exact safe
 | @tail records record action c d e path actual projected ih =>
  intro table fixed shape safe
  have parent := path.to_browser_run
  have currentShape := ActiveStackShape.browser_run_shape b _ c d parent shape
  have same := StoreFunctionFrames.browser_run_funcs b _ c d parent
  exact step_origins b action d e actual records table record (same.trans fixed) currentShape
   (ih table fixed shape safe) projected

/-- Starting at the exact basic body of a native entry, every current active
child was born in this SAME actual scope prefix and has a trace within it. -/
theorem native_body_origins (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (arity : Nat) (body : Wasm.Expr) (records : List StepRecord) (current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,frame,[.label arity [] (toEList body)],world⟩ current) :
 JournalScopeHistory.codeOrigins b records store.funcs current.store current.world current.code := by
 apply run_origins b records _ current run store.funcs rfl
 · have plain : ActiveStackShape.plain (toEList body) := by
    clear run
    induction body with
    | nil => trivial
    | cons first rest ih => exact ih
   have shape := shape_plain _ plain
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst] using shape
 · have basic := basic_origins b [] store.funcs store world body
   simpa [JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins] using basic
end SectorLisp.WasmBridge.ProjectedScopeOrigins
#print axioms SectorLisp.WasmBridge.ProjectedScopeOrigins.step_origins
#print axioms SectorLisp.WasmBridge.ProjectedScopeOrigins.run_origins
#print axioms SectorLisp.WasmBridge.ProjectedScopeOrigins.native_body_origins
