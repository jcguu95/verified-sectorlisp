import SectorLispWasm.ScopeSourceLift
import SectorLispWasm.CollectBody
namespace SectorLisp.WasmBridge.CollectorArgumentEmbedding
open Wasm IrisWasm JournalFrameOrigins

set_option maxRecDepth 100000 in
/-- The shipped collector16 closure takes two inputs, six locals and one result. -/
theorem allocated_collect : RepairedInitialization.allocated.funcs[16]?=
 some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32] [.i32])
  [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body) := by decide +kernel

def childFrame (mark result : Wasm.Value) : Frame :=
 {inst:=RepairedInitialization.inst,locs:=[mark,result]++nZeros [.i32,.i32,.i32,.i32,.i32,.i32]}
def childBody : List AdministrativeInstruction := [.label 1 [] (toEList CollectBody.body)]
def childCode (mark result : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] [.local 1 (childFrame mark result) childBody]]

/-- Construct the exact collector step at the derived two-argument source. -/
theorem known_step (store : StoreRecord) (caller : Frame) (mark result : Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs) :
 Reduce store caller (CollectorReadHistory.invokeCode mark result) store caller (childCode mark result) := by
 have lookup : store.funcs[16]?=some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32] [.i32])
  [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body) := by rw [funcs];exact allocated_collect
 have flat : Reduce store caller (vToEList [mark,result]++[.invoke 16]) store caller
  [.local 1 (childFrame mark result) childBody] :=
  Reduce.invokeNative (.funcNative RepairedInitialization.inst (.tf [.i32,.i32] [.i32])
   [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body) [.i32,.i32] [.i32,.i32,.i32,.i32,.i32,.i32]
   [mark,result] 2 6 (nZeros [.i32,.i32,.i32,.i32,.i32,.i32]) RepairedInitialization.inst
   lookup rfl rfl rfl rfl rfl rfl rfl rfl rfl
 exact Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) flat
  (by simp [CollectorReadHistory.invokeCode,vToEList,lfilled,lfill,constList])
  (by simp [childCode,lfilled,lfill,constList])

private theorem step_exact (b : HostBindings) (action : BrowserAction) (initial current : BrowserConfig)
 (result : List AdministrativeInstruction) (depth : Nat)
 (known : Reduce initial.store initial.frame initial.code initial.store initial.frame result)
 (first : firstInstr initial.code=some (.invoke 16,depth)) (actual : BrowserStep b action initial current) :
 action=.internal ∧ current=⟨initial.store,initial.frame,result,initial.world⟩ := by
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
 | @host store caller code world tf index args hole reply pending response =>
  have source : llfill hole [.callHost tf (.hostfuncidx index) args]=code := of_to_val _ _ pending
  obtain ⟨hostDepth,hostFirst⟩ := ApplicationTrapHistory.host_first hole tf index args
  rw [source,first] at hostFirst
  simp at hostFirst

/-- Identify the exact two arguments in the SAME actual parent record. Only the
old slice source is used: its new result is derived by lifting and comparing
with this actual parent reduction. Unrelated nested invocations cannot replace it. -/
theorem argument_embedding (b : HostBindings) (record : StepRecord) (caller after : Frame)
 (next : List AdministrativeInstruction) (mark result : Wasm.Value)
 (funcs : record.before.store.funcs=RepairedInitialization.allocated.funcs)
 (slice : CoreSlice record.before.frame record.before.code record.after.frame record.after.code
  caller (CollectorReadHistory.invokeCode mark result) after next)
 (actual : BrowserStep b record.action record.before record.after) :
 Embedding record record.before.store record.before.store record.before.world caller caller
  (vToEList [mark,result]++[.invoke 16]) [.local 1 (childFrame mark result) childBody] := by
 obtain ⟨parentResult,parentStep,parentSlice⟩ := ScopeSourceLift.lift slice (childCode mark result)
  (known_step record.before.store caller mark result funcs)
 obtain ⟨depth,first⟩ := ScopeSourceLift.starts slice 1
  (by simp [CollectorReadHistory.invokeCode,firstInstr,firstInstrInstr,findFirstSome])
 obtain ⟨actionEq,afterEq⟩ := step_exact b record.action record.before record.after parentResult depth parentStep first actual
 have source : LfilledInd 1 (.rec_ [] 1 [] (.base [] []) [])
  (vToEList [mark,result]++[.invoke 16]) (CollectorReadHistory.invokeCode mark result) := by
  exact LfilledInd.lfilledRec 0 [] 1 [] (.base [] []) []
   [.basic (.const mark),.basic (.const result),.invoke 16] _ rfl
   (LfilledInd.lfilledBase [] [.basic (.const mark),.basic (.const result),.invoke 16] [] rfl)
 have target : LfilledInd 1 (.rec_ [] 1 [] (.base [] []) [])
  [.local 1 (childFrame mark result) childBody] (childCode mark result) := by
  exact LfilledInd.lfilledRec 0 [] 1 [] (.base [] []) []
   [.local 1 (childFrame mark result) childBody] _ rfl
   (LfilledInd.lfilledBase [] [.local 1 (childFrame mark result) childBody] [] rfl)
 refine ⟨actionEq,rfl,by rw [afterEq],rfl,by rw [afterEq],?_⟩
 rw [afterEq]
 exact .trans parentSlice (.label source target)
end SectorLisp.WasmBridge.CollectorArgumentEmbedding
#print axioms SectorLisp.WasmBridge.CollectorArgumentEmbedding.allocated_collect
#print axioms SectorLisp.WasmBridge.CollectorArgumentEmbedding.known_step
#print axioms SectorLisp.WasmBridge.CollectorArgumentEmbedding.argument_embedding
