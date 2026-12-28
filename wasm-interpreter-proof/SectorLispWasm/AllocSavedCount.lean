import SectorLispWasm.AllocIndexSteps
import SectorLispWasm.ActualGlobalWrite
import SectorLispWasm.RequireGuardValue

namespace SectorLisp.WasmBridge.AllocSavedCount
open Wasm IrisWasm JournalFrameOrigins

def compareCode (index limit : I32) (tail : List AdministrativeInstruction) : List AdministrativeInstruction :=
 [.label 1 [] ([const32 index,const32 limit,.basic (.relop .i32 (.i (.lt .u))),
  const32 2,const32 0,.basic (.call 5)]++tail)]

/-- The actual caller comparison has its precise require argument and unchanged
store/frame/world, with an arbitrary passive tail. -/
theorem comparison_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (index limit : I32) (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,compareCode index limit tail,world⟩ current) :
 action=.internal ∧ current=⟨store,frame,[.label 1 []
  (const32 (UnsignedCountArithmetic.guardWord index limit)::const32 2::const32 0::.basic (.call 5)::tail)],world⟩ := by
 have flat : Reduce store frame
  ([const32 index,const32 limit,.basic (.relop .i32 (.i (.lt .u)))]++[const32 2,const32 0,.basic (.call 5)]++tail)
  store frame (const32 (UnsignedCountArithmetic.guardWord index limit)::const32 2::const32 0::.basic (.call 5)::tail) := by
  simpa only [UnsignedCountArithmetic.guardWord,const32,List.cons_append,List.nil_append,List.append_assoc] using
   SectorLisp.WasmBridge.reduce_append
    (Reduce.simple (ReduceSimple.relop (v1:=.int32 index) (v2:=.int32 limit) (t:=.i32)
     (op:=.i (.lt .u)) rfl rfl rfl)) ([const32 2,const32 0,.basic (.call 5)]++tail)
 have known : Reduce store frame (compareCode index limit tail) store frame [.label 1 []
  (const32 (UnsignedCountArithmetic.guardWord index limit)::const32 2::const32 0::.basic (.call 5)::tail)] := by
  simpa only [compareCode,List.cons_append,List.nil_append,List.append_assoc] using
   (Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) flat
    (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList]))
 cases actual with
 | internal actual =>
  rcases reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,impossible⟩ := grow
    simp [compareCode,firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
  · obtain ⟨_,_,_,impossible,_⟩ := trap
    simp [compareCode,firstInstr,firstInstrInstr,findFirstSome,const32] at impossible
 | host pending response =>
  rw [val_head_stuck_reduce known] at pending
  contradiction

/-- The SAME actual save/guard/read/add/write history writes index+1 to the
mapped count global and derives its natural nonwrapping value from require.
No initial slot/global presence, room, nonzero or future-success premise is
supplied. Program-counter shapes and primitive closure lookups remain explicit;
the initial native12/whole-journal phase association is a separate obligation. -/
theorem guarded_write (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (owner : Instance) (requireAddress abortAddress : Nat) (index limit : I32)
 (guardTail : List AdministrativeInstruction)
 (saveAction compareAction readAction addAction writeAction : BrowserAction)
 (afterSave compareConfig afterCompare readConfig middle writeConfig final : BrowserConfig)
 (beforeGuard afterGuard : List StepRecord) (compareRecord readRecord addRecord writeRecord : StepRecord)
 (saveActual : BrowserStep b saveAction
  ⟨store,frame,[.label 1 [] (const32 index::.basic (.setLocal 2)::toEList (AllocBody.body.drop 3))],world⟩ afterSave)
 (front : JournalScopeHistory.ProjectedRun b beforeGuard afterSave compareConfig)
 (compareShape : compareConfig.code=compareCode index limit guardTail)
 (compareActual : BrowserStep b compareAction compareConfig afterCompare)
 (compareLocated : JournalScopeHistory.Projection compareRecord compareAction compareConfig afterCompare)
 (back : JournalScopeHistory.ProjectedRun b afterGuard afterCompare readConfig)
 (readShape : readConfig.code=AllocIndexSteps.readCode)
 (readActual : BrowserStep b readAction readConfig middle)
 (readLocated : JournalScopeHistory.Projection readRecord readAction readConfig middle)
 (addActual : BrowserStep b addAction middle writeConfig)
 (addLocated : JournalScopeHistory.Projection addRecord addAction middle writeConfig)
 (writeActual : BrowserStep b writeAction writeConfig final)
 (writeLocated : JournalScopeHistory.Projection writeRecord writeAction writeConfig final)
 (requireBinding : compareConfig.frame.inst.funcs[5]?=some requireAddress)
 (requireClosure : compareConfig.store.funcs[requireAddress]?=some
  (.funcNative owner (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
 (abortBinding : owner.funcs[4]?=some abortAddress)
 (abortClosure : compareConfig.store.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
 ∃ address old,
 2<frame.locs.length ∧ saveAction=.internal ∧ compareAction=.internal ∧
 readAction=.internal ∧ addAction=.internal ∧ writeAction=.internal ∧
 readConfig.frame.locs[2]?=some (.int32 index) ∧
 readConfig.frame.inst.globs[1]?=some address ∧ readConfig.store.globals[address]?=some old ∧
 final=⟨writeGlobal readConfig.store address old (.int32 (index+1)),readConfig.frame,
  [.label 1 [] allocReturnFragment],readConfig.world⟩ ∧
 final.store.globals[address]?=some {old with val:=.int32 (index+1)} ∧
 index.toNat < limit.toNat ∧ (index+1).toNat=index.toNat+1 ∧ index.toNat < (index+1).toNat ∧
 JournalScopeHistory.ProjectedRun b
  ((beforeGuard++[compareRecord])++afterGuard++[readRecord,addRecord,writeRecord]) afterSave final := by
 have compareExact : compareAction=.internal ∧ afterCompare=⟨compareConfig.store,compareConfig.frame,
  [.label 1 [] (const32 (UnsignedCountArithmetic.guardWord index limit)::const32 2::const32 0::.basic (.call 5)::guardTail)],
  compareConfig.world⟩ := by
  apply comparison_step b compareConfig.store compareConfig.frame compareConfig.world index limit guardTail
   compareAction afterCompare
  rcases compareConfig with ⟨compareStore,compareFrame,compareInstructions,compareWorld⟩
  change compareInstructions=compareCode index limit guardTail at compareShape
  subst compareInstructions
  exact compareActual
 obtain ⟨rfl,compareEqual⟩ := compareExact
 have oneCompare : JournalScopeHistory.ProjectedRun b [compareRecord] compareConfig afterCompare :=
  .tail (.refl _) compareActual compareLocated
 have savedRun := ApplicationChildExit.append (ApplicationChildExit.append front oneCompare) back
 obtain ⟨bound,saveInternal,slot,readInternal,addInternal,writeEqual,_⟩ :=
  AllocIndexSteps.saved_read_add b store frame world index saveAction readAction addAction afterSave
   readConfig middle writeConfig ((beforeGuard++[compareRecord])++afterGuard) readRecord addRecord
   saveActual savedRun readShape readActual readLocated addActual addLocated
 have guardRun := JournalScopeHistory.ProjectedRun.tail
  (JournalScopeHistory.ProjectedRun.tail back readActual readLocated) addActual addLocated
 have owned : CallerOpcodeExit.Source (.setGlobal 1) writeConfig.code := by
  rw [writeEqual]
  exact CallerOpcodeExit.count_write_source (.int32 (index+1)) allocReturnFragment
 have nonzero := RequireGuardValue.call_nonzero b compareConfig.store compareConfig.frame compareConfig.world owner
  requireAddress abortAddress (UnsignedCountArithmetic.guardWord index limit) 2 0 guardTail
  (afterGuard++[readRecord]++[addRecord]) writeConfig requireBinding requireClosure abortBinding abortClosure
  (by rw [compareEqual] at guardRun; simpa [vToEList,const32] using guardRun) owned
 have room := (UnsignedCountArithmetic.guard_nonzero_iff index limit).mp nonzero
 obtain ⟨noWrap,increase⟩ := UnsignedCountArithmetic.increment_nowrap index limit room
 have actualWrite : BrowserStep b writeAction ⟨readConfig.store,readConfig.frame,
  [.label 1 [] (const32 (index+1)::.basic (.setGlobal 1)::allocReturnFragment)],readConfig.world⟩ final := by
  rw [writeEqual] at writeActual
  exact writeActual
 obtain ⟨writeInternal,address,old,binding,found,equal,lookup⟩ := ActualGlobalWrite.browser_write 1 b
  readConfig.store readConfig.frame readConfig.world (.int32 (index+1)) allocReturnFragment writeAction final actualWrite
 have joined := JournalScopeHistory.ProjectedRun.tail
  (JournalScopeHistory.ProjectedRun.tail (JournalScopeHistory.ProjectedRun.tail savedRun readActual readLocated)
   addActual addLocated) writeActual writeLocated
 exact ⟨address,old,bound,saveInternal,rfl,readInternal,addInternal,writeInternal,slot,binding,found,
  equal,lookup,room,noWrap,increase,by simpa [List.append_assoc] using joined⟩

end SectorLisp.WasmBridge.AllocSavedCount
#print axioms SectorLisp.WasmBridge.AllocSavedCount.comparison_step
#print axioms SectorLisp.WasmBridge.AllocSavedCount.guarded_write
