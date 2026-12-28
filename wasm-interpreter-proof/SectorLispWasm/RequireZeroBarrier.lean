import SectorLispWasm.RequireCountReturn

namespace SectorLisp.WasmBridge.RequireZeroBarrier
open Wasm IrisWasm JournalFrameOrigins IrisWasm.Helpers.ReduceDetPrelude

private theorem label_step (arity : Nat) {store : StoreRecord} {child : Frame}
 {body next : List AdministrativeInstruction} (known : Reduce store child body store child next) :
 Reduce store child [.label arity [] body] store child [.label arity [] next] := by
 exact Reduce.label _ _ 1 (.rec_ [] arity [] (.base [] []) []) known
  (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])

/-- Every actual reply at abort4 is impossible, including arbitrary enclosing
host contexts. Core cannot reduce the foundation's pending host value. -/
theorem abort_no_step (b : HostBindings) (initial current : BrowserConfig) (action : BrowserAction)
 (tf : FunctionType) (args : List Wasm.Value) (hole : Llholed)
 (pending : toVal initial.code=some (.callHostV tf (.hostfuncidx 4) args hole)) :
 ¬ BrowserStep b action initial current := by
 intro actual
 cases actual with
 | internal actual =>
  rw [val_head_stuck_reduce actual] at pending
  contradiction
 | host observed response =>
  have same := Option.some.inj (pending.symm.trans observed)
  cases same
  simp [BrowserResponse,browserReply] at response

/-- Peel a known nongrow/nontrap child step from the SAME supplied parent run.
The endpoint must be this caller's count opcode, so an unfinished child cannot
replace it. This is inversion of the actual run, not selection of another run. -/
private theorem peel (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (body next tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (opcode : AdministrativeInstruction) (depth : Nat)
 (known : Reduce store child body store child next)
 (first : firstInstr body=some (opcode,depth))
 (noGrow : ∀ memory, opcode≠.basic (.growMemory memory)) (noTrap : opcode≠.trap)
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (.local 0 child body::tail)],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 ∃ record rest, records=record::rest ∧ JournalScopeHistory.ProjectedRun b rest
  ⟨store,caller,[.label 1 [] (.local 0 child next::tail)],world⟩ current := by
 rcases run.uncons with ⟨_,equal⟩ | ⟨record,rest,middle,action,split,actual,located,back⟩
 · subst current
   exact False.elim (CallerOpcodeExit.no_labeled_child (.setGlobal 1) child 0 body tail owned)
 · have inside : Reduce store caller [.local 0 child body] store caller [.local 0 child next] :=
    Reduce.local known
   have appended : Reduce store caller (.local 0 child body::tail) store caller (.local 0 child next::tail) := by
    simpa using SectorLisp.WasmBridge.reduce_append inside tail
   have parent : Reduce store caller [.label 1 [] (.local 0 child body::tail)] store caller
      [.label 1 [] (.local 0 child next::tail)] := label_step 1 appended
   have parentFirst : firstInstr [.label 1 [] (.local 0 child body::tail)]=some (opcode,depth+2) := by
    simp only [firstInstr_cons,firstInstrInstr_label,firstInstrInstr_local,first]
   have exactStep : action=.internal ∧ middle=⟨store,caller,[.label 1 [] (.local 0 child next::tail)],world⟩ := by
    cases actual with
    | internal actual =>
     rcases reduce_det parent actual with equal | grow | trap
     · simp only [Prod.mk.injEq] at equal
       obtain ⟨rfl,rfl,rfl⟩ := equal
       exact ⟨rfl,rfl⟩
     · obtain ⟨memory,depth,impossible⟩ := grow
       rw [parentFirst] at impossible
       exact False.elim (noGrow memory (Prod.mk.inj (Option.some.inj impossible)).1)
     · obtain ⟨depth,_,_,impossible,_⟩ := trap
       rw [parentFirst] at impossible
       exact False.elim (noTrap (Prod.mk.inj (Option.some.inj impossible)).1)
    | host pending response =>
     rw [val_head_stuck_reduce parent] at pending
     contradiction
   obtain ⟨rfl,rfl⟩ := exactStep
   exact ⟨record,rest,split,back⟩

private def failure : Wasm.Expr := [.getLocal 1,.getLocal 2,.call 4,.unreachable]
private def branch : BasicInstruction := .if_ (.result none) failure []
private def phase (code detail : I32) (address : Nat) : Nat → List AdministrativeInstruction
 | 0 => [.label 0 [] (toEList GuardBody.requireBody)]
 | 1 => [.label 0 [] [const32 0,.basic (.testop .i32 .eqz),.basic branch]]
 | 2 => [.label 0 [] [const32 1,.basic branch]]
 | 3 => [.label 0 [] [.basic (.block (.result none) failure)]]
 | 4 => [.label 0 [] [.label 0 [] (toEList failure)]]
 | 5 => [.label 0 [] [.label 0 [] [const32 code,.basic (.getLocal 2),.basic (.call 4),.basic .unreachable]]]
 | 6 => [.label 0 [] [.label 0 [] [const32 code,const32 detail,.basic (.call 4),.basic .unreachable]]]
 | 7 => [.label 0 [] [.label 0 [] [const32 code,const32 detail,.invoke address,.basic .unreachable]]]
 | _ => [.label 0 [] [.label 0 [] [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4)
          [.int32 code,.int32 detail],.basic .unreachable]]]

/-- Zero require follows its actual false-guard branch to abort4, which has no
normal browser answer. Thus no supplied actual parent prefix can expose this
caller's count write while preserving the original zero argument. -/
theorem zero_no_write (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (address : Nat) (code detail : I32)
 (tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (binding : owner.funcs[4]?=some address)
 (closure : store.funcs[address]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (.local 0 (RequireCountReturn.frame owner (.int32 0) (.int32 code) (.int32 detail))
    RequireCountReturn.body::tail)],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) : False := by
 let child := RequireCountReturn.frame owner (.int32 0) (.int32 code) (.int32 detail)
 let ph := phase code detail address
 change JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (.local 0 child (ph 0)::tail)],world⟩ current at run
 have h0 : Reduce store child (ph 0) store child (ph 1) := by
  apply label_step 0
  simpa only [ph,phase,GuardBody.requireBody,toEList,List.map_cons,List.map_nil,branch,failure,List.cons_append,List.nil_append,const32] using
   SectorLisp.WasmBridge.reduce_append (Reduce.getLocal (s:=store) (f:=child) (j:=0)
    (by simp [child,RequireCountReturn.frame])) [.basic (.testop .i32 .eqz),.basic branch]
 have h1 : Reduce store child (ph 1) store child (ph 2) := by
  apply label_step 0
  simpa [ph,phase,const32,wasmBool,Int.ieqz,Int.ieq,Int.zero,Int.one] using
   SectorLisp.WasmBridge.reduce_append (Reduce.simple (s:=store) (f:=child) (ReduceSimple.testopI32 (c:=0))) [.basic branch]
 have h2 : Reduce store child (ph 2) store child (ph 3) := by
  apply label_step 0
  exact Reduce.simple (ReduceSimple.ifTrue (by decide))
 have h3 : Reduce store child (ph 3) store child (ph 4) := by
  apply label_step 0
  exact Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl
 have h4 : Reduce store child (ph 4) store child (ph 5) := by
  apply label_step 0
  apply label_step 0
  simpa [ph,phase,failure,toEList,const32] using
   SectorLisp.WasmBridge.reduce_append (Reduce.getLocal (s:=store) (f:=child) (j:=1)
    (by simp [child,RequireCountReturn.frame])) [.basic (.getLocal 2),.basic (.call 4),.basic .unreachable]
 have h5 : Reduce store child (ph 5) store child (ph 6) := by
  apply label_step 0
  apply label_step 0
  simpa [ph,phase,const32] using
   SectorLisp.WasmBridge.reduce_context (Reduce.getLocal (s:=store) (f:=child) (j:=2)
    (by simp [child,RequireCountReturn.frame])) [const32 code] [.basic (.call 4),.basic .unreachable] rfl
 have h6 : Reduce store child (ph 6) store child (ph 7) := by
  apply label_step 0
  apply label_step 0
  simpa [ph,phase] using SectorLisp.WasmBridge.reduce_context
   (Reduce.call (s:=store) (f:=child) (i:=4) (by simpa [child,RequireCountReturn.frame] using binding))
   [const32 code,const32 detail] [.basic .unreachable] rfl
 have h7 : Reduce store child (ph 7) store child (ph 8) := by
  apply label_step 0
  apply label_step 0
  have invoke : Reduce store child [const32 code,const32 detail,.invoke address] store child
   [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 code,.int32 detail]] :=
    by
     simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using
      (Reduce.invokeHost (f:=child) (vcs:=[.int32 code,.int32 detail]) (ves:=[const32 code,const32 detail])
       (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)) 0 2 closure rfl rfl rfl rfl rfl)
  simpa [ph,phase] using SectorLisp.WasmBridge.reduce_append invoke [.basic .unreachable]
 obtain ⟨record0,records1,_,run1⟩ := peel b store caller child world (ph 0) (ph 1) tail
  records current (.basic (.getLocal 0)) 1 h0
  (by simp only [ph,phase,GuardBody.requireBody,toEList,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run owned
 obtain ⟨record1,records2,_,run2⟩ := peel b store caller child world (ph 1) (ph 2) tail
  records1 current (.basic (.testop .i32 .eqz)) 1 h1
  (by simp only [ph,phase,branch,failure,const32,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run1 owned
 obtain ⟨record2,records3,_,run3⟩ := peel b store caller child world (ph 2) (ph 3) tail
  records2 current (.basic branch) 1 h2
  (by simp only [ph,phase,branch,failure,const32,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run2 owned
 obtain ⟨record3,records4,_,run4⟩ := peel b store caller child world (ph 3) (ph 4) tail
  records3 current (.basic (.block (.result none) failure)) 1 h3
  (by simp only [ph,phase,failure,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run3 owned
 obtain ⟨record4,records5,_,run5⟩ := peel b store caller child world (ph 4) (ph 5) tail
  records4 current (.basic (.getLocal 1)) 2 h4
  (by simp only [ph,phase,toEList,failure,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run4 owned
 obtain ⟨record5,records6,_,run6⟩ := peel b store caller child world (ph 5) (ph 6) tail
  records5 current (.basic (.getLocal 2)) 2 h5
  (by simp only [ph,phase,const32,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run5 owned
 obtain ⟨record6,records7,_,run7⟩ := peel b store caller child world (ph 6) (ph 7) tail
  records6 current (.basic (.call 4)) 2 h6
  (by simp only [ph,phase,const32,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run6 owned
 obtain ⟨record7,records8,_,run8⟩ := peel b store caller child world (ph 7) (ph 8) tail
  records7 current (.invoke address) 2 h7
  (by simp only [ph,phase,const32,firstInstr,firstInstrInstr,findFirstSome,List.map_cons,List.map_nil])
  (by intro memory equal; cases equal) (by intro equal; cases equal) run7 owned
 let hole : Llholed := .label [] 1 [] (.local [] 0 child
  (.label [] 0 [] (.label [] 0 [] (.base [] [.basic .unreachable]) []) []) tail) []
 have pending : toVal [.label 1 [] (.local 0 child (ph 8)::tail)]=some
  (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 code,.int32 detail] hole) := by
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 code,.int32 detail] hole)
 rcases run8.uncons with ⟨_,equal⟩ | ⟨record,rest,middle,action,_,actual,_,_⟩
 · subst current
   exact CallerOpcodeExit.no_labeled_child (.setGlobal 1) child 0 (ph 8) tail owned
 · exact abort_no_step b _ middle action (.tf [.i32,.i32] []) [.int32 code,.int32 detail] hole pending actual

end SectorLisp.WasmBridge.RequireZeroBarrier
#print axioms SectorLisp.WasmBridge.RequireZeroBarrier.abort_no_step

#print axioms SectorLisp.WasmBridge.RequireZeroBarrier.zero_no_write
