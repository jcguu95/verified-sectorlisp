import SlispCompiler.Correctness.FullImageGcRelocationRoutes
import SlispCompiler.Correctness.FullRuntimeOriginalWindow
import SectorLisp.X86.GcEnter

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def RawGcLabelsResolved (image : Image) : Prop :=
  lookupLabel image.labels (Full.rawLabel 249) = .ok 249 ∧
  lookupLabel image.labels (Full.rawLabel 308) = .ok 308

/-- The two GC continuation labels are external runtime offsets, so successful
    assembly resolves them to the actual original-runtime instruction
    addresses rather than merely to existential targets. -/
theorem assemble_rawGcLabels {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset))) = .ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 249) = .ok 249 ∧
    lookupLabel labels (Full.rawLabel 308) = .ok 308 := by
  constructor <;> apply assemble_external_lookup (assembled := assembled) <;>
    rfl

set_option maxHeartbeats 1000000 in
theorem compileImage_rawGcLabels_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) RawGcLabelsResolved := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,RawGcLabelsResolved]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_rawGcLabels]

theorem fullCompile_rawGcLabels {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    RawGcLabelsResolved image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_rawGcLabels_satisfies source) compiled

private theorem architectureSteps_append {m n : Nat}
    {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

private theorem gcReadonly_trans {before middle after : State}
    (first : EvalReadOnly before middle) (second : EvalReadOnly middle after) :
    EvalReadOnly before after :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,
    second.registers.trans first.registers,second.direction.trans first.direction,
    second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

private theorem gcStackCmp_readonly (state : State) :
    EvalReadOnly state (RuntimeCore.execute false nativeConsCmpInstruction 4 state) :=
  ⟨nativeCons_cmp_memory state,nativeCons_cmp_segments state,
    nativeCons_cmp_registers state,rfl,rfl,rfl⟩

private theorem gcDiCmp_readonly (state : State) :
    EvalReadOnly state (RuntimeCore.execute false nativeGcDiCmpInstruction 2 state) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem gcGuardSkip_readonly (state : State) :
    EvalReadOnly state (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 state) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem gcRelativeJump_readonly (state : State) (site target : Nat) :
    EvalReadOnly state
      (RuntimeCore.execute false (nativeGcRelativeJumpInstruction site target) 3 state) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The old route preserves the caller frame through both conditional
branches. Each branch uses its frame theorem instead of definitional equality. -/
theorem fullImageGcOldRouteAfter_readonly (machine : State) (target oldTarget : Nat) :
    EvalReadOnly machine (fullImageGcOldRouteAfter machine target oldTarget) := by
  let patched := fullImageGcPatchAfter machine target
  let compared := fullImageGcGuardAfterCmp machine target
  let branched := fullImageGcGuardAfterBranch machine target
  let skipped := fullImageGcGuardAfterSkip machine target
  let diCompared := fullImageGcDiAfterCmp machine target
  let diBranched := fullImageGcDiAfterBranch machine target
  have patch : EvalReadOnly machine patched := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cmp : EvalReadOnly patched compared := gcStackCmp_readonly patched
  have branch : EvalReadOnly compared branched :=
    ⟨nativeCons_guardBranch_memory compared,nativeCons_guardBranch_segments compared,
      nativeCons_guardBranch_registers compared,
      congrArg Flags.direction (nativeCons_guardBranch_flags compared),
      congrArg Flags.interrupt (nativeCons_guardBranch_flags compared),
      congrArg Flags.trap (nativeCons_guardBranch_flags compared)⟩
  have skip : EvalReadOnly branched skipped := gcGuardSkip_readonly branched
  have diCmp : EvalReadOnly skipped diCompared := gcDiCmp_readonly skipped
  have diBranch : EvalReadOnly diCompared diBranched :=
    ⟨nativeCons_guardBranch_memory diCompared,nativeCons_guardBranch_segments diCompared,
      nativeCons_guardBranch_registers diCompared,
      congrArg Flags.direction (nativeCons_guardBranch_flags diCompared),
      congrArg Flags.interrupt (nativeCons_guardBranch_flags diCompared),
      congrArg Flags.trap (nativeCons_guardBranch_flags diCompared)⟩
  have jump : EvalReadOnly diBranched
      (fullImageGcOldRouteAfter machine target oldTarget) :=
    gcRelativeJump_readonly diBranched (target+19) oldTarget
  exact gcReadonly_trans (gcReadonly_trans (gcReadonly_trans
    (gcReadonly_trans (gcReadonly_trans (gcReadonly_trans patch cmp) branch) skip)
      diCmp) diBranch) jump

/-- The fresh route preserves the same caller frame through both branches and
its two concrete relative jumps. -/
theorem fullImageGcFreshRouteAfter_readonly (machine : State) (target freshTarget : Nat) :
    EvalReadOnly machine (fullImageGcFreshRouteAfter machine target freshTarget) := by
  let patched := fullImageGcPatchAfter machine target
  let compared := fullImageGcGuardAfterCmp machine target
  let branched := fullImageGcGuardAfterBranch machine target
  let skipped := fullImageGcGuardAfterSkip machine target
  let diCompared := fullImageGcDiAfterCmp machine target
  let diBranched := fullImageGcDiAfterBranch machine target
  have patch : EvalReadOnly machine patched := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cmp : EvalReadOnly patched compared := gcStackCmp_readonly patched
  have branch : EvalReadOnly compared branched :=
    ⟨nativeCons_guardBranch_memory compared,nativeCons_guardBranch_segments compared,
      nativeCons_guardBranch_registers compared,
      congrArg Flags.direction (nativeCons_guardBranch_flags compared),
      congrArg Flags.interrupt (nativeCons_guardBranch_flags compared),
      congrArg Flags.trap (nativeCons_guardBranch_flags compared)⟩
  have skip : EvalReadOnly branched skipped := gcGuardSkip_readonly branched
  have diCmp : EvalReadOnly skipped diCompared := gcDiCmp_readonly skipped
  have diBranch : EvalReadOnly diCompared diBranched :=
    ⟨nativeCons_guardBranch_memory diCompared,nativeCons_guardBranch_segments diCompared,
      nativeCons_guardBranch_registers diCompared,
      congrArg Flags.direction (nativeCons_guardBranch_flags diCompared),
      congrArg Flags.interrupt (nativeCons_guardBranch_flags diCompared),
      congrArg Flags.trap (nativeCons_guardBranch_flags diCompared)⟩
  have skipJump : EvalReadOnly diBranched (fullImageGcFreshSkipAfter machine target) :=
    gcRelativeJump_readonly diBranched (target+16) (target+22)
  have jump : EvalReadOnly (fullImageGcFreshSkipAfter machine target)
      (fullImageGcFreshRouteAfter machine target freshTarget) :=
    gcRelativeJump_readonly (fullImageGcFreshSkipAfter machine target) (target+22) freshTarget
  exact gcReadonly_trans (gcReadonly_trans (gcReadonly_trans (gcReadonly_trans
    (gcReadonly_trans (gcReadonly_trans (gcReadonly_trans patch cmp) branch) skip)
      diCmp) diBranch) skipJump) jump

/-- The raw249 old-cell body is likewise instruction-level: after the common
route it executes the actual original-runtime `XCHG AX,DI; RET` pair and
returns the candidate word to the saved caller. -/
theorem FullImageGcRaw304Pre.gc_old_target_body
    {text : String} {image : Image} {machine : State}
    {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord)
    (old : candidateWord.toNat < thresholdWord.toNat) :
    ∃ target,
      lookupLabel image.labels 7 = .ok target ∧
      let atTarget := fullImageGcOldRouteAfter machine target 249
      let out := consTail250After (consTail249After atTarget)
      ArchitectureCore.Steps 7 machine atTarget ∧
      ArchitectureCore.Steps 2 atTarget out ∧
      ArchitectureCore.Steps 9 machine out ∧
      out.regs .ax = candidateWord ∧
      out.regs .sp = atTarget.regs .sp+2 ∧
      out.ip = loadWord atTarget .ss (atTarget.regs .sp) ∧
      out.memory = atTarget.memory ∧
      out.segments = atTarget.segments := by
  obtain ⟨target,oldTarget,found,oldFound,routeSteps,landed⟩ :=
    pre.gc_old_relocation compiled old
  have raw := fullCompile_rawGcLabels compiled
  have oldTargetEq : oldTarget = 249 := by
    rw [raw.1] at oldFound
    exact (Except.ok.inj oldFound).symm
  subst oldTarget
  let atTarget := fullImageGcOldRouteAfter machine target 249
  let afterXchg := consTail249After atTarget
  let out := consTail250After afterXchg
  have runtimeAt : RuntimePatchesLoaded image atTarget := by
    intro offset byte selected
    change atTarget.memory _ = byte
    rw [show atTarget.memory = machine.memory by
      exact (fullImageGcOldRouteAfter_readonly machine target 249).memory]
    exact pre.runtimeWrites offset byte selected
  have csAt : atTarget.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change atTarget.segments .cs = _
    rw [show atTarget.segments = machine.segments by
      exact (fullImageGcOldRouteAfter_readonly machine target 249).segments]
    exact pre.codeSegment
  have window : RuntimeOriginalWindowLoaded image atTarget 246 6 :=
    fullCompile_consTail_originalWindow compiled runtimeAt
  have first : ArchitectureCore.Step atTarget afterXchg :=
    runtimeOriginalWindow_consTail_step_249 window csAt landed
  have windowAfter : RuntimeOriginalWindowLoaded image afterXchg 246 6 :=
    consTail_originalWindow_after249 window
  have csAfter : afterXchg.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [afterXchg,(consTail249After_frame atTarget).2.2.2.2.1] using csAt
  have ipAfter : afterXchg.ip = BitVec.ofNat 16 250 :=
    consTail249After_ip landed
  have second : ArchitectureCore.Step afterXchg out :=
    runtimeOriginalWindow_consTail_step_250 windowAfter csAfter ipAfter
  have bodySteps : ArchitectureCore.Steps 2 atTarget out :=
    .succ first (.succ second (.zero _))
  refine ⟨target,found,routeSteps,bodySteps,
    architectureSteps_append routeSteps bodySteps,?_,?_,?_,?_,?_⟩
  · calc
      out.regs .ax = afterXchg.regs .ax := by
        exact consTail250After_reg_frame afterXchg .ax (by decide)
      _ = atTarget.regs .di := (consTail249After_frame atTarget).2.1
      _ = machine.regs .di :=
        congrFun (fullImageGcOldRouteAfter_readonly machine target 249).registers .di
      _ = candidateWord := pre.candidate
  · exact (consTail250After_frame afterXchg).2.1
  · exact (consTail250After_frame afterXchg).1
  · rw [(consTail250After_frame afterXchg).2.2.1,
      (consTail249After_frame atTarget).2.2.2.1]
  · rw [(consTail250After_frame afterXchg).2.2.2.1,
      (consTail249After_frame atTarget).2.2.2.2.1]

/-- The same old-cell trace exposes the complete caller frame needed by the
recursive postcondition.  This theorem records total memory/segment equality,
the protected-register frame and DF preservation against the original raw304
state rather than the intermediate raw249 state. -/
theorem FullImageGcRaw304Pre.gc_old_target_owned_frame
    {text : String} {image : Image} {machine : State}
    {candidateWord thresholdWord : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRaw304Pre image machine candidateWord thresholdWord)
    (old : candidateWord.toNat < thresholdWord.toNat) :
    ∃ target,
      lookupLabel image.labels 7 = .ok target ∧
      let atTarget := fullImageGcOldRouteAfter machine target 249
      let afterXchg := consTail249After atTarget
      let out := consTail250After afterXchg
      ArchitectureCore.Steps 9 machine out ∧
      out.regs .ax = candidateWord ∧
      out.regs .sp = machine.regs .sp+2 ∧
      out.ip = loadWord machine .ss (machine.regs .sp) ∧
      out.memory = machine.memory ∧
      out.segments = machine.segments ∧
      (∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp →
        out.regs reg = machine.regs reg) ∧
      out.flags.direction = machine.flags.direction := by
  obtain ⟨target,found,routeSteps,bodySteps,totalSteps,rootWord,sp,returned,
      memory,segments⟩ := pre.gc_old_target_body compiled old
  let atTarget := fullImageGcOldRouteAfter machine target 249
  let afterXchg := consTail249After atTarget
  let out := consTail250After afterXchg
  have atTargetMemory : atTarget.memory = machine.memory :=
    (fullImageGcOldRouteAfter_readonly machine target 249).memory
  have atTargetSegments : atTarget.segments = machine.segments :=
    (fullImageGcOldRouteAfter_readonly machine target 249).segments
  have atTargetSp : atTarget.regs .sp = machine.regs .sp :=
    congrFun (fullImageGcOldRouteAfter_readonly machine target 249).registers .sp
  have memoryBefore : out.memory = machine.memory :=
    memory.trans atTargetMemory
  have segmentsBefore : out.segments = machine.segments :=
    segments.trans atTargetSegments
  have spBefore : out.regs .sp = machine.regs .sp+2 := by
    rw [sp,atTargetSp]
  have returnedBefore : out.ip = loadWord machine .ss (machine.regs .sp) := by
    rw [returned]
    change loadWord atTarget .ss (atTarget.regs .sp) = _
    unfold loadWord
    rw [atTargetSegments,atTargetSp,atTargetMemory]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp →
      out.regs reg = machine.regs reg := by
    intro reg notAx notDi notSp
    calc
      out.regs reg = afterXchg.regs reg :=
        consTail250After_reg_frame afterXchg reg notSp
      _ = atTarget.regs reg :=
        consTail249After_reg_frame atTarget reg notAx notDi
      _ = machine.regs reg :=
        congrFun (fullImageGcOldRouteAfter_readonly machine target 249).registers reg
  have direction : out.flags.direction = machine.flags.direction := by
    calc
      out.flags.direction = afterXchg.flags.direction :=
        congrArg Flags.direction (consTail250After_frame afterXchg).2.2.2.2
      _ = atTarget.flags.direction :=
        congrArg Flags.direction (consTail249After_frame atTarget).2.2.2.2.2
      _ = machine.flags.direction :=
        (fullImageGcOldRouteAfter_readonly machine target 249).direction
  exact ⟨target,found,totalSteps,rootWord,spBefore,returnedBefore,memoryBefore,
    segmentsBefore,registers,direction⟩

/-- The old-cell continuation now reaches and executes its complete target
    body in the actual full image.  The two original-runtime instructions are
    XCHG AX,DI and RET; the result frame exposes exactly the candidate return
    word and saved caller continuation without claiming the still-missing
    logical GC staging contract. -/
theorem FullImageGcDiPre.gc_old_target_body {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (ip : machine.ip = BitVec.ofNat 16 304)
    (old : (encodePtr candidate).toNat <
      (encodePtr environment).toNat) :
    ∃ target,
      lookupLabel image.labels 7 = .ok target ∧
      let atTarget := fullImageGcOldRouteAfter machine target 249
      let out := consTail250After (consTail249After atTarget)
      ArchitectureCore.Steps 7 machine atTarget ∧
      ArchitectureCore.Steps 2 atTarget out ∧
      ArchitectureCore.Steps 9 machine out ∧
      out.regs .ax = encodePtr candidate ∧
      out.regs .sp = atTarget.regs .sp+2 ∧
      out.ip = loadWord atTarget .ss (atTarget.regs .sp) ∧
      out.memory = atTarget.memory ∧
      out.segments = atTarget.segments := by
  exact (pre.toFullImageGcRaw304Pre ip).gc_old_target_body compiled old

/-- Existing legacy fresh-cell GC theorems cannot be reused by identifying
    their entry state with a full-image state: their resource contract fixes
    CS=0x07c0 while the successful full compiler fixes CS=0x2000. -/
theorem FullImageGcDiPre.not_gcFrameResources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment candidate : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate) :
    ¬ GcFrameResources machine := by
  intro legacy
  have fullCs : machine.segments .cs = (0x2000 : Word) := by
    calc
      _ = BitVec.ofNat 16 image.executionSegment :=
        pre.toFullImageGcGuardPre.toFullImageCallPre.codeSegment
      _ = BitVec.ofNat 16 0x2000 := by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]
      _ = (0x2000 : Word) := by decide
  have impossible : (0x2000 : Word) = (0x07c0 : Word) :=
    fullCs.symm.trans legacy.cs
  exact (show (0x2000 : Word) ≠ (0x07c0 : Word) by decide) impossible

/-- A generalized fresh-cell refinement must also replace the inherited Eval
    environment word with the collector's mark word (or relate the two).
    This equality is the exact additional obligation exposed by retaining both
    contracts; it is not derivable from `FullImageGcDiPre` alone. -/
theorem FullImageGcDiPre.environment_eq_mark_of_markWord {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark : Nat} {environment candidate : Ptr}
    (pre : FullImageGcDiPre image semantic machine limit reserve
      environment candidate)
    (markWord : machine.regs .dx = encodeCell mark) :
    encodePtr environment = encodeCell mark :=
  pre.toFullImageGcGuardPre.toFullImageCallPre.environmentWord.symm.trans
    markWord

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_rawGcLabels
#print axioms SlispCompiler.Correctness.FullImageGcDiPre.gc_old_target_body
#print axioms SlispCompiler.Correctness.FullImageGcDiPre.not_gcFrameResources
#print axioms SlispCompiler.Correctness.FullImageGcDiPre.environment_eq_mark_of_markWord

#print axioms SlispCompiler.Correctness.fullImageGcOldRouteAfter_readonly
