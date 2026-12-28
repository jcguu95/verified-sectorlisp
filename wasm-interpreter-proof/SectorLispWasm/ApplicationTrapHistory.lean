import SectorLispWasm.ApplicationChildExit
namespace SectorLisp.WasmBridge.ApplicationTrapHistory
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude

/-- A typed-host pending context has its actual callHost as the first instruction. -/
theorem host_first (hole : Llholed) (tf : FunctionType) (index : Nat) (args : List Wasm.Value) :
 ∃ depth, firstInstr (llfill hole [.callHost tf (.hostfuncidx index) args])=
  some (.callHost tf (.hostfuncidx index) args,depth) := by
 induction hole with
 | base pre post =>
  simp only [llfill,List.append_assoc]
  rw [first_instr_const _ _ (v_to_e_is_const_list pre)]
  exact ⟨0,by simp [firstInstr,firstInstrInstr,findFirstSome]⟩
 | label pre arity continuation inner post ih =>
  obtain ⟨depth,first⟩ := ih
  simp only [llfill]
  rw [first_instr_const _ _ (v_to_e_is_const_list pre)]
  exact ⟨depth+1,by rw [firstInstr_cons,firstInstrInstr_label,first]⟩
 | «local» pre arity child inner post ih =>
  obtain ⟨depth,first⟩ := ih
  simp only [llfill]
  rw [first_instr_const _ _ (v_to_e_is_const_list pre)]
  exact ⟨depth+1,by rw [firstInstr_cons,firstInstrInstr_local,first]⟩

/-- Actual trap propagation at this caller scope. The passive tail is arbitrary. -/
inductive Trapped : List AdministrativeInstruction → Prop where
 | flat (front tail : List AdministrativeInstruction) (constant : constList front=true) : Trapped (front++ .trap::tail)
 | labeled (front tail : List AdministrativeInstruction) (constant : constList front=true) :
   Trapped [.label 1 [] (front++ .trap::tail)]

theorem Trapped.first {code : List AdministrativeInstruction} (trapped : Trapped code) :
 ∃ depth, firstInstr code=some (.trap,depth) := by
 cases trapped with
 | flat front tail constant => exact ⟨0,firstInstr_trap constant⟩
 | labeled front tail constant =>
  exact ⟨1,by rw [firstInstr_cons,firstInstrInstr_label,firstInstr_trap constant]⟩

/-- All actual Core trap successors remain trapped. Neither a grow nor a chosen
successful reduction is substituted for the supplied actual step. -/
theorem Trapped.reduce {store out : StoreRecord} {caller after : Frame}
 {code next : List AdministrativeInstruction} (trapped : Trapped code)
 (actual : Reduce store caller code out after next) : Trapped next := by
 cases trapped with
 | flat front tail constant =>
  obtain ⟨_,_,values,rest,equal,valuesConst⟩ := reduce_trap_first actual rfl constant
  rw [equal]
  exact .flat values rest valuesConst
 | labeled front tail constant =>
  rcases inv_label actual with ⟨_,_,returned⟩ | ⟨bodyNext,inside,equal⟩
  · rcases returned with ⟨bodyConst,_⟩ | ⟨_,rfl⟩ | ⟨depth,hole,values,valuesConst,_,filled,_⟩
    · have absent : firstInstr (front++ .trap::tail)=none := by
       simpa using first_instr_const _ [] bodyConst
      rw [firstInstr_trap constant] at absent
      contradiction
    · exact .flat [] [] rfl
    · have first : firstInstr (values++[.basic (.br depth)])=some (.basic (.br depth),0) := by
       rw [first_instr_const _ _ valuesConst]
       simp [firstInstr,firstInstrInstr,findFirstSome]
      have located := starts_with_lfilled (.basic (.br depth)) 0 _ _ _ _ first filled
      rw [firstInstr_trap constant] at located
      simp at located
  · obtain ⟨_,_,values,rest,bodyEq,valuesConst⟩ := reduce_trap_first inside rfl constant
    rw [equal,bodyEq]
    exact .labeled values rest valuesConst

/-- Typed hosts cannot execute at a trapped first instruction; every actual
browser transition therefore preserves this trap scope. -/
theorem Trapped.step {b : HostBindings} {action : BrowserAction} {initial current : BrowserConfig}
 (trapped : Trapped initial.code) (actual : BrowserStep b action initial current) : Trapped current.code := by
 cases actual with
 | internal actual => exact trapped.reduce actual
 | @host store caller code world tf index args hole reply pending response =>
  have source : llfill hole [.callHost tf (.hostfuncidx index) args]=code := of_to_val _ _ pending
  obtain ⟨hostDepth,hostFirst⟩ := host_first hole tf index args
  rw [source] at hostFirst
  obtain ⟨trapDepth,trapFirst⟩ := trapped.first
  rw [trapFirst] at hostFirst
  simp at hostFirst

/-- Trap propagation covers every actual prefix and arbitrary host/growth rules. -/
theorem Trapped.run {b : HostBindings} {actions : List BrowserAction} {initial current : BrowserConfig}
 (trapped : Trapped initial.code) (actual : BrowserRun b actions initial current) : Trapped current.code := by
 induction actual with
 | refl c => exact trapped
 | tail path step ih => exact (ih trapped).step step

theorem Trapped.no_direct {caller after : Frame} {code next : List AdministrativeInstruction}
 (trapped : Trapped code) (direct : CollectInvokeOwners.DirectInvoke16 caller code after next) : False := by
 obtain ⟨trapDepth,trapFirst⟩ := trapped.first
 obtain ⟨invokeDepth,invokeFirst⟩ := ApplicationPreambleHistory.direct_first direct
 rw [trapFirst] at invokeFirst
 simp at invokeFirst

/-- The same actual projected suffix cannot reach a direct collector after a
child traps. No seed, frame/table or future-child-success premise is required. -/
theorem projected_no_direct {b : HostBindings} {records : List JournalFrameOrigins.StepRecord}
 {initial current : BrowserConfig} {after : Frame} {next : List AdministrativeInstruction}
 (trapped : Trapped initial.code) (run : JournalScopeHistory.ProjectedRun b records initial current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) : False := by
 exact (trapped.run run.to_browser_run).no_direct direct
end SectorLisp.WasmBridge.ApplicationTrapHistory
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.host_first
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.first
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.reduce
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.step
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.run
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.Trapped.no_direct
#print axioms SectorLisp.WasmBridge.ApplicationTrapHistory.projected_no_direct
