import SectorLisp.Intel8086.TimingReferenceData
import SectorLisp.Intel8086.ExecutionData

namespace SectorLisp.Intel8086.JccTableFlags

open TimingRows

/-- Exact Table2-21 unchanged-flag subset. This relation is intentionally
restricted to blank-only rows; it does not reinterpret undefined/affected
cells as preservation or accept a caller-supplied expected flag value. -/
def unchangedCells : FlagEffects :=
  ⟨.blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank, .blank⟩

def Corresponds (source : FlagEffects) (before after : Flags) : Prop :=
  source = unchangedCells ∧ after = before

/-- These sixteen source rows are the actual distinct condition encodings.
JC/JNC are additional presentation aliases, not extra condition encodings.
PDF79..82, printed2-56..59; exact source page hashes live in reference. -/
def conditionRow : Condition → ReferenceRow
  | .o => reference .row093
  | .no => reference .row090
  | .b => reference .row073
  | .ae => reference .row072
  | .e => reference .row077
  | .ne => reference .row089
  | .be => reference .row074
  | .a => reference .row071
  | .s => reference .row095
  | .ns => reference .row092
  | .p => reference .row094
  | .np => reference .row091
  | .l => reference .row080
  | .ge => reference .row079
  | .le => reference .row081
  | .g => reference .row078

def conditionFamily : Condition → Family
  | .o => .JO | .no => .JNO | .b => .JB | .ae => .JAE
  | .e => .JE | .ne => .JNE | .be => .JBE | .a => .JA
  | .s => .JS | .ns => .JNS | .p => .JP | .np => .JNP
  | .l => .JL | .ge => .JGE | .le => .JLE | .g => .JG

/-- Finite source transcription check, not execution over constant CPU inputs. -/
theorem condition_source_family (condition : Condition) :
    (conditionRow condition).family = conditionFamily condition := by
  cases condition <;> rfl

theorem condition_source_form (condition : Condition) :
    (conditionRow condition).form = .short_label := by
  cases condition <;> rfl

theorem condition_source_unchanged (condition : Condition) :
    (conditionRow condition).flags = unchangedCells := by
  cases condition <;> rfl

/-- Universal semantic correspondence: actual conditionalData consults
actual input flags to select branch direction, changes IP, and preserves
all nine flags on both branches, matching the independently indexed table. -/
theorem conditional_data_corresponds (before : ArchitecturalState)
    (condition : Condition) (displacement : Byte) (length : Nat) :
    Corresponds (conditionRow condition).flags before.flags
      (ControlFlow.conditionalData before condition displacement length).flags :=
  ⟨condition_source_unchanged condition,
    ControlFlow.conditional_flags before condition displacement length⟩

/-- The corresponding data result is an actual ExecutionData conditional
constructor, not a separate simulated endpoint or free post-state. -/
theorem actual_conditional_action {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) (selected : Option Segment) (length : Nat)
    (before : ArchitecturalState) (world : World) (condition : Condition)
    (displacement : Byte) :
    ExecutionData.Action platform profiles selected length
      (.conditionalJump condition displacement) before world []
      (ControlFlow.conditionalData before condition displacement length) world :=
  ExecutionData.Action.conditional condition displacement before world

/-- Actual retirement may update pending causes, recognition, queue and
LOCK, but it preserves the arch produced by this real conditional action.
The source flag comparison is against consumed.arch, the actual action input;
no assumption about an unrelated original or caller-chosen CPU result is used. -/
theorem conditional_retirement_corresponds (began consumed : Machine)
    (condition : Condition) (displacement : Byte) (length : Nat)
    (sampling : Retirement.TrapSampling) :
    Corresponds (conditionRow condition).flags consumed.arch.flags
      (Retirement.finishData (.conditionalJump condition displacement) began
        {consumed with arch :=
          ControlFlow.conditionalData consumed.arch condition displacement length}
        .completed sampling).arch.flags := by
  refine ⟨condition_source_unchanged condition, ?_⟩
  calc
    (Retirement.finishData (.conditionalJump condition displacement) began
      {consumed with arch :=
        ControlFlow.conditionalData consumed.arch condition displacement length}
      .completed sampling).arch.flags =
      (ControlFlow.conditionalData consumed.arch condition displacement length).flags :=
        congrArg (fun arch : ArchitecturalState => arch.flags)
          (Retirement.finish_keeps_actual_arch (.conditionalJump condition displacement)
            began {consumed with arch :=
              ControlFlow.conditionalData consumed.arch condition displacement length}
            .completed sampling)
    _ = consumed.arch.flags :=
      ControlFlow.conditional_flags consumed.arch condition displacement length

/-- One end-to-end data/retirement witness for every condition and input.
This proves flags correspondence only. It does not claim decode/prefix,
unique execution, clock timing, interrupt servicing or full manual closure. -/
theorem actual_action_and_retirement_correspond {World : Type}
    (platform : OperandBus.Platform World) (profiles : ExecutionData.Profiles)
    (selected : Option Segment) (length : Nat) (began consumed : Machine)
    (world : World) (condition : Condition) (displacement : Byte)
    (sampling : Retirement.TrapSampling) :
    ExecutionData.Action platform profiles selected length
      (.conditionalJump condition displacement) consumed.arch world []
      (ControlFlow.conditionalData consumed.arch condition displacement length) world ∧
    Corresponds (conditionRow condition).flags consumed.arch.flags
      (Retirement.finishData (.conditionalJump condition displacement) began
        {consumed with arch :=
          ControlFlow.conditionalData consumed.arch condition displacement length}
        .completed sampling).arch.flags :=
  ⟨actual_conditional_action platform profiles selected length consumed.arch world
    condition displacement,
    conditional_retirement_corresponds began consumed condition displacement length sampling⟩

/-- Dependent inversion over ANY actual relation proof, not existence of a
chosen constructor. Every broad family alternative reduces to an impossible
family-index constructor (DecimalSignAdapter reduces to False); only the
actual conditional constructor survives. Thus neither World nor beats nor
the architectural post-state can be chosen independently by another action. -/
theorem conditional_action_inversion {World : Type}
    {platform : OperandBus.Platform World} {profiles : ExecutionData.Profiles}
    {selected : Option Segment} {length : Nat} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    {condition : Condition} {displacement : Byte}
    (execution : ExecutionData.Action platform profiles selected length
      (.conditionalJump condition displacement) before world beats after finalWorld) :
    after = ControlFlow.conditionalData before condition displacement length ∧
      finalWorld = world ∧ beats = [] := by
  cases execution <;> first
  | (rename_i data; cases data; done)
  | exact ⟨rfl, rfl, rfl⟩

/-- Universal actual-action correspondence for arbitrary results: all nine
source blank cells preserve FLAGS, the device World is the actual input
World, and no data bus beats occur. Branch IP is also fixed by inversion. -/
theorem every_conditional_action_corresponds {World : Type}
    {platform : OperandBus.Platform World} {profiles : ExecutionData.Profiles}
    {selected : Option Segment} {length : Nat} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    {condition : Condition} {displacement : Byte}
    (execution : ExecutionData.Action platform profiles selected length
      (.conditionalJump condition displacement) before world beats after finalWorld) :
    Corresponds (conditionRow condition).flags before.flags after.flags ∧
      finalWorld = world ∧ beats = [] := by
  rcases conditional_action_inversion execution with ⟨rfl, rfl, rfl⟩
  exact ⟨conditional_data_corresponds before condition displacement length, rfl, rfl⟩

/-- Universal arbitrary-action-result theorem through actual retirement.
Pending causes/queue/LOCK may change; retirement retains the actual after.arch
and cannot fabricate different flags. No equality or desired output is an
assumption: each is derived by dependent inversion from execution. -/
theorem every_conditional_action_retirement_corresponds {World : Type}
    {platform : OperandBus.Platform World} {profiles : ExecutionData.Profiles}
    {selected : Option Segment} {length : Nat} {began consumed : Machine}
    {after : ArchitecturalState} {world finalWorld : World}
    {beats : List BusAccess.Beat} {condition : Condition} {displacement : Byte}
    (sampling : Retirement.TrapSampling)
    (execution : ExecutionData.Action platform profiles selected length
      (.conditionalJump condition displacement) consumed.arch world beats after finalWorld) :
    Corresponds (conditionRow condition).flags consumed.arch.flags
      (Retirement.finishData (.conditionalJump condition displacement) began
        {consumed with arch := after} .completed sampling).arch.flags ∧
      finalWorld = world ∧ beats = [] := by
  rcases conditional_action_inversion execution with ⟨rfl, rfl, rfl⟩
  exact ⟨conditional_retirement_corresponds began consumed condition displacement
    length sampling, rfl, rfl⟩

end SectorLisp.Intel8086.JccTableFlags

#print axioms SectorLisp.Intel8086.JccTableFlags.condition_source_family
#print axioms SectorLisp.Intel8086.JccTableFlags.condition_source_form
#print axioms SectorLisp.Intel8086.JccTableFlags.condition_source_unchanged
#print axioms SectorLisp.Intel8086.JccTableFlags.conditional_data_corresponds
#print axioms SectorLisp.Intel8086.JccTableFlags.actual_conditional_action
#print axioms SectorLisp.Intel8086.JccTableFlags.conditional_retirement_corresponds
#print axioms SectorLisp.Intel8086.JccTableFlags.actual_action_and_retirement_correspond

#print axioms SectorLisp.Intel8086.JccTableFlags.conditional_action_inversion
#print axioms SectorLisp.Intel8086.JccTableFlags.every_conditional_action_corresponds
#print axioms SectorLisp.Intel8086.JccTableFlags.every_conditional_action_retirement_corresponds
