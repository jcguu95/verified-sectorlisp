import SectorLispWasm.AllocLocalSlots
import SectorLispWasm.CollectorLocalRead
import SectorLispWasm.UnsignedCountArithmetic

namespace SectorLisp.WasmBridge.AllocIndexSteps
open Wasm IrisWasm JournalFrameOrigins

def readCode : List AdministrativeInstruction := [.label 1 []
 (.basic (.getLocal 2)::const32 1::.basic (.binop .i32 (.i .add))::.basic (.setGlobal 1)::allocReturnFragment)]
def writeCode (index : I32) : List AdministrativeInstruction := [.label 1 []
 (const32 (index+1)::.basic (.setGlobal 1)::allocReturnFragment)]

/-- Exact correspondence to the decoded count-increment and return suffix. -/
theorem read_fragment_exact : toEList (AllocBody.body.drop 25)=
 .basic (.getLocal 2)::const32 1::.basic (.binop .i32 (.i .add))::.basic (.setGlobal 1)::allocReturnFragment := by
 decide +kernel

/-- The actual read consumes the same caller local2, with an arbitrary tail. -/
theorem read_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (index : I32) (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (lookup : frame.locs[2]?=some (.int32 index))
 (actual : BrowserStep b action ⟨store,frame,[.label 1 [] (.basic (.getLocal 2)::tail)],world⟩ current) :
 action=.internal ∧ current=⟨store,frame,[.label 1 [] (const32 index::tail)],world⟩ := by
 obtain ⟨value,found,internal,equal⟩ := CollectorLocalRead.browser_labeled_read 2 b store frame world tail action current actual
 have same : value=.int32 index := Option.some.inj (found.symm.trans lookup)
 subst value
 exact ⟨internal,equal⟩

/-- Every supplied actual add after that read produces the same index+1.
Its tail is passive; no success or no-wrap premise is supplied for this word fact. -/
theorem add_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (index : I32) (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,
  [.label 1 [] (const32 index::const32 1::.basic (.binop .i32 (.i .add))::tail)],world⟩ current) :
 action=.internal ∧ current=⟨store,frame,[.label 1 [] (const32 (index+1)::tail)],world⟩ := by
 have flat : Reduce store frame (const32 index::const32 1::.basic (.binop .i32 (.i .add))::tail)
  store frame (const32 (index+1)::tail) := by
  simpa using SectorLisp.WasmBridge.reduce_append (SectorLisp.WasmBridge.add_step store frame index 1) tail
 have known : Reduce store frame
  [.label 1 [] (const32 index::const32 1::.basic (.binop .i32 (.i .add))::tail)]
  store frame [.label 1 [] (const32 (index+1)::tail)] :=
  Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) flat
   (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])
 cases actual with
 | internal actual =>
  rcases reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
  · obtain ⟨_,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
 | host pending response =>
  rw [val_head_stuck_reduce known] at pending
  contradiction

/-- The real save, SAME supplied projected alloc tail, actual read and actual
add identify the count-write operand with the original saved index+1. All
parent records/projections are retained; no initial slot bound or future child
success is assumed. This ends at the source of the still-unexecuted write. -/
theorem saved_read_add (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (index : I32) (saveAction readAction addAction : BrowserAction)
 (afterSave readConfig middle writeConfig : BrowserConfig)
 (records : List StepRecord) (readRecord addRecord : StepRecord)
 (saveActual : BrowserStep b saveAction
  ⟨store,frame,[.label 1 [] (const32 index::.basic (.setLocal 2)::toEList (AllocBody.body.drop 3))],world⟩ afterSave)
 (savedRun : JournalScopeHistory.ProjectedRun b records afterSave readConfig)
 (readShape : readConfig.code=readCode)
 (readActual : BrowserStep b readAction readConfig middle)
 (readLocated : JournalScopeHistory.Projection readRecord readAction readConfig middle)
 (addActual : BrowserStep b addAction middle writeConfig)
 (addLocated : JournalScopeHistory.Projection addRecord addAction middle writeConfig) :
 2<frame.locs.length ∧ saveAction=.internal ∧ readConfig.frame.locs[2]?=some (.int32 index) ∧
 readAction=.internal ∧ addAction=.internal ∧
 writeConfig=⟨readConfig.store,readConfig.frame,writeCode index,readConfig.world⟩ ∧
 JournalScopeHistory.ProjectedRun b (records++[readRecord,addRecord]) afterSave writeConfig := by
 obtain ⟨bound,internal,lookup⟩ := AllocLocalSlots.saved_tail_slot b store frame world (.int32 index)
  saveAction afterSave readConfig saveActual _ savedRun.to_browser_run
 have readExact : readAction=.internal ∧ middle=⟨readConfig.store,readConfig.frame,
  [.label 1 [] (const32 index::const32 1::.basic (.binop .i32 (.i .add))::.basic (.setGlobal 1)::allocReturnFragment)],
  readConfig.world⟩ := by
  apply read_step b readConfig.store readConfig.frame readConfig.world index _ readAction middle lookup
  rcases readConfig with ⟨readStore,readFrame,readInstructions,readWorld⟩
  change readInstructions=readCode at readShape
  subst readInstructions
  exact readActual
 obtain ⟨rfl,rfl⟩ := readExact
 obtain ⟨rfl,equal⟩ := add_step b readConfig.store readConfig.frame readConfig.world index
  (.basic (.setGlobal 1)::allocReturnFragment) addAction writeConfig addActual
 have joined := JournalScopeHistory.ProjectedRun.tail
  (JournalScopeHistory.ProjectedRun.tail savedRun readActual readLocated) addActual addLocated
 exact ⟨bound,internal,lookup,rfl,rfl,equal,by simpa using joined⟩

end SectorLisp.WasmBridge.AllocIndexSteps
#print axioms SectorLisp.WasmBridge.AllocIndexSteps.read_fragment_exact
#print axioms SectorLisp.WasmBridge.AllocIndexSteps.read_step
#print axioms SectorLisp.WasmBridge.AllocIndexSteps.add_step
#print axioms SectorLisp.WasmBridge.AllocIndexSteps.saved_read_add
