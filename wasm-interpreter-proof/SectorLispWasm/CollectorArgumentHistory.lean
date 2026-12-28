import SectorLispWasm.CollectorInvokeStop
namespace SectorLisp.WasmBridge.CollectorArgumentHistory
open Wasm IrisWasm JournalFrameOrigins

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

/-- The real read3/read5/call16 records are mandatory before the specified
owned invocation. Their successful lookups and exact two-constant source are
conclusions. The remaining projected run is empty by the actual caller invariant. -/
theorem projected_arguments (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (instanceEq : caller.inst=RepairedInitialization.inst) (records : List StepRecord)
 (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,CollectorReadHistory.read3Code,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ mark result first second third,
 records=[first,second,third] ∧ caller.locs[3]?=some mark ∧ caller.locs[5]?=some result ∧
 current=⟨store,caller,CollectorReadHistory.invokeCode mark result,world⟩ ∧
 BrowserStep b .internal ⟨store,caller,CollectorReadHistory.read3Code,world⟩
  ⟨store,caller,CollectorReadHistory.read5Code mark,world⟩ ∧
 JournalScopeHistory.Projection first .internal ⟨store,caller,CollectorReadHistory.read3Code,world⟩
  ⟨store,caller,CollectorReadHistory.read5Code mark,world⟩ ∧
 BrowserStep b .internal ⟨store,caller,CollectorReadHistory.read5Code mark,world⟩
  ⟨store,caller,CollectorReadHistory.callCode mark result,world⟩ ∧
 JournalScopeHistory.Projection second .internal ⟨store,caller,CollectorReadHistory.read5Code mark,world⟩
  ⟨store,caller,CollectorReadHistory.callCode mark result,world⟩ ∧
 BrowserStep b .internal ⟨store,caller,CollectorReadHistory.callCode mark result,world⟩
  ⟨store,caller,CollectorReadHistory.invokeCode mark result,world⟩ ∧
 JournalScopeHistory.Projection third .internal ⟨store,caller,CollectorReadHistory.callCode mark result,world⟩
  ⟨store,caller,CollectorReadHistory.invokeCode mark result,world⟩ := by
 obtain ⟨first,rest1,middle1,action1,equal1,actual1,projection1,suffix1⟩ :=
  open_phase b records _ current (.basic (.getLocal 3)) 1 after next
   (by simp [CollectorReadHistory.read3Code,firstInstr,firstInstrInstr,findFirstSome])
   (by intro impossible;cases impossible) run direct
 obtain ⟨mark,found3,rfl,rfl⟩ := CollectorReadHistory.read3_step b store caller world action1 middle1 actual1
 obtain ⟨second,rest2,middle2,action2,equal2,actual2,projection2,suffix2⟩ :=
  open_phase b rest1 _ current (.basic (.getLocal 5)) 1 after next
   (by simp [CollectorReadHistory.read5Code,firstInstr,firstInstrInstr,findFirstSome])
   (by intro impossible;cases impossible) suffix1 direct
 obtain ⟨result,found5,rfl,rfl⟩ := CollectorReadHistory.read5_step b store caller world mark action2 middle2 actual2
 obtain ⟨third,rest3,middle3,action3,equal3,actual3,projection3,suffix3⟩ :=
  open_phase b rest2 _ current (.basic (.call 16)) 1 after next
   (by simp [CollectorReadHistory.callCode,firstInstr,firstInstrInstr,findFirstSome])
   (by intro impossible;cases impossible) suffix2 direct
 obtain ⟨rfl,rfl⟩ := CollectorReadHistory.resolve_step b store caller world instanceEq mark result action3 middle3 actual3
 obtain ⟨restEq,currentEq⟩ := CollectorInvokeStop.terminal b store caller world mark result funcs tables instanceEq
  rest3 current after next suffix3 direct
 exact ⟨mark,result,first,second,third,by simp [equal1,equal2,equal3,restEq],found3,found5,currentEq,
  actual1,projection1,actual2,projection2,actual3,projection3⟩
end SectorLisp.WasmBridge.CollectorArgumentHistory
#print axioms SectorLisp.WasmBridge.CollectorArgumentHistory.projected_arguments
