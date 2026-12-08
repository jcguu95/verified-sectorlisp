import SectorLisp.X86.ArchitectureCore
import SectorLisp.X86.PrintObservedFirmwareEnvironment
import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.RuntimeObservedGoals
import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.PutCharEntry

namespace SectorLisp.X86.FirmwareBoundaryDraft

/-- UNCOMPILED finite actual CPU path to its first specified boundary.
No Lisp result, interpreter endpoint or chosen BIOS service output is used. -/
inductive FirmwareUntil (halt : State → Prop) : Nat → State → State → Prop where
  | zero (st : State) (stopped : halt st) : FirmwareUntil halt 0 st st
  | succ {count : Nat} {before middle out : State} :
      ¬ halt before → ArchitectureCore.Step before middle →
      FirmwareUntil halt count middle out → FirmwareUntil halt (count+1) before out

/-- The outer IRET has the original entered interrupt frame's SS and SP.
Nested IRETs at other frame positions do not satisfy this boundary. -/
def OuterIretBoundary (entered current : State) : Prop :=
  current.segments .ss=entered.segments .ss ∧
    current.regs .sp=entered.regs .sp ∧
    ArchitectureCore.decode (fetch current)=some (.iret,1)

theorem firmware_until_erases {halt : State → Prop} {count : Nat} {before out : State}
    (run : FirmwareUntil halt count before out) : ArchitectureCore.Steps count before out := by
  induction run with
  | zero st stopped => exact ArchitectureCore.Steps.zero st
  | succ outside step tail ih => exact ArchitectureCore.Steps.succ step ih

theorem firmware_until_stopped {halt : State → Prop} {count : Nat} {before out : State}
    (run : FirmwareUntil halt count before out) : halt out := by
  induction run with
  | zero st stopped => exact stopped
  | succ outside step tail ih => exact ih

theorem outer_boundary_here {entered : State}
    (decoded : ArchitectureCore.decode (fetch entered)=some (.iret,1)) :
    OuterIretBoundary entered entered := ⟨rfl,rfl,decoded⟩

/-- At an already reached boundary the admitted body is exactly zero steps;
this is a consequence of the trace definition, not a supplied firmware count. -/
theorem firmware_until_zero_of_initial_boundary
    {halt : State → Prop} {count : Nat} {before out : State}
    (run : FirmwareUntil halt count before out) (stopped : halt before) :
    count=0 ∧ out=before := by
  cases run with
  | zero st boundary => exact ⟨rfl,rfl⟩
  | succ outside step tail => exact False.elim (outside stopped)

end SectorLisp.X86.FirmwareBoundaryDraft

#print axioms SectorLisp.X86.FirmwareBoundaryDraft.firmware_until_erases
#print axioms SectorLisp.X86.FirmwareBoundaryDraft.firmware_until_stopped
#print axioms SectorLisp.X86.FirmwareBoundaryDraft.outer_boundary_here
#print axioms SectorLisp.X86.FirmwareBoundaryDraft.firmware_until_zero_of_initial_boundary


namespace SectorLisp.X86.ContextualFirmwareDesignDraft

/-- UNCOMPILED interface prototype only. Compatible is independent of Lisp
results. No inhabitant of either contract, hardware availability or repair of
an unrestricted original theorem is asserted. -/
structure CompatibleSupplyAndPreservation (Compatible : State → BiosWorld → Prop) where
  printSupply : ∀ (before : State) (world : BiosWorld),
    Compatible before world → RuntimeCodeLoaded before → before.ip=149 →
    before.segments .cs=0x7c0 → before.segments .ss=0x7c0 →
    518≤(before.regs .sp).toNat → (before.regs .sp).toNat+1<32768 →
    Nonempty (TeletypeFirmwareWitness (putCharRequestState before) world)
  printPreservation : ∀ (before : State) (world : BiosWorld),
    Compatible before world → RuntimeCodeLoaded before → before.ip=149 →
    before.segments .cs=0x7c0 → before.segments .ss=0x7c0 →
    518≤(before.regs .sp).toNat → (before.regs .sp).toNat+1<32768 →
    TeletypeFirmwareAssumption (putCharRequestState before) world
  tokenSupply : ∀ (scratch : Nat) (records : List (Nat × List Byte)) (finish : Nat)
    {semantic : AssemblyLisp.EvalState} {st : State} {world : BiosWorld} {token : List Byte},
    Compatible st world →
    TokenLoopReady semantic st scratch token records finish world.keys.length →
    st.ip=88 → world.keys≠[] → TokenIterationFirmware st world
  tokenPreservation : ∀ (scratch : Nat) (records : List (Nat × List Byte)) (finish : Nat)
    {semantic : AssemblyLisp.EvalState} {st : State} {world : BiosWorld} {token : List Byte},
    Compatible st world →
    TokenLoopReady semantic st scratch token records finish world.keys.length →
    st.ip=88 → TokenIterationFirmwareAssumption st world

/-- An actual write frame: every byte outside the interpreter boot region
is unchanged. This is a sufficient CPU guard, not a claim about every CPU
instruction or physical BIOS. It must be produced from actual prefix writes. -/
def OutsideInterpreterWriteFrame (before out : State) : Prop :=
  ∀ point : Address, (point.toNat<31744 ∨ 97280≤point.toNat) →
    out.memory point=before.memory point

/-- Only protected firmware image/vector bytes must survive a service body.
Other external BIOS/BDA/display bytes may change. Protected is independently
specified, never chosen from an expected Lisp output. -/
def FirmwareByteFrame (Protected : Address → Prop) (before out : State) : Prop :=
  ∀ point : Address, Protected point → out.memory point=before.memory point

/-- Guarded obligations only: no transport over unrelated DS stores or
unrestricted INT layouts. Neither guards nor a concrete instance are proved.
The supplied actual call still has its original arbitrary finite body; a
first-handler-boundary or all-body preservation proof remains separate. -/
structure GuardedCompatibleTransport (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop) : Prop where
  footprintOutside : ∀ point, Protected point → point.toNat<31744 ∨ 97280≤point.toNat
  cpu : ∀ {before out : State} {world : BiosWorld},
    Compatible before world → RuntimeCore.Step before out →
    OutsideInterpreterWriteFrame before out → Compatible out world
  service : ∀ {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent},
    Compatible before world → InterruptLayout before →
    BiosMachineCall count before out world after event →
    FirmwareByteFrame Protected before out → Compatible out after

/-- The NEW admitted path reaches its first decoded IRET at the original
entered SS/SP frame. Nested other-frame IRETs may occur in the actual path.
This uses the exact source-only FirmwareBoundaryDraft dependency above. -/
abbrev FirstIretFirmwareBody (count : Nat) (entered exited : State) : Prop :=
  FirmwareBoundaryDraft.FirmwareUntil
    (FirmwareBoundaryDraft.OuterIretBoundary entered) count entered exited

theorem first_iret_body_steps {count : Nat} {entered exited : State}
    (body : FirstIretFirmwareBody count entered exited) :
    ArchitectureCore.Steps count entered exited :=
  FirmwareBoundaryDraft.firmware_until_erases body

theorem first_iret_body_returned {count : Nat} {entered exited : State}
    (body : FirstIretFirmwareBody count entered exited) :
    ArchitectureCore.decode (fetch exited)=some (.iret,1) :=
  (FirmwareBoundaryDraft.firmware_until_stopped body).2.2

/-- Actual independent ABI selected only by the observed service kind.
No Lisp result, interpreter endpoint or desired output bytes occur. -/
def ServiceFirmwareAbi (before exited : State) (image : Word) : BiosEvent → Prop
  | .keyboard _ => KeyboardFirmwareFrame before exited image
  | .teletype _ => PutCharFirmwareFrame before exited image

/-- A NEW visibly admitted environment call. Its endpoint and count are
constructed from actual INT/body/IRET, never assumed equal to a Lisp result.
Layout, first-IRET boundary, ABI and protected frame are explicit restrictions. -/
inductive AdmittedBiosCall (Protected : Address → Prop) :
    Nat → State → State → BiosWorld → BiosWorld → BiosEvent → Prop where
  | run {before exited : State} {world after : BiosWorld} {event : BiosEvent}
      {vector : Byte} {image : Word} {firmwareCount : Nat}
      (layout : InterruptLayout before)
      (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
      (valid : FlagsImage before.flags image)
      (body : FirstIretFirmwareBody firmwareCount (interruptData before vector 2 image) exited)
      (service : BiosService (interruptData before vector 2 image) exited world after event)
      (vectorMatches : BiosVectorMatches vector event)
      (abi : ServiceFirmwareAbi before exited image event)
      (frame : FirmwareByteFrame Protected before (iretData exited)) :
      AdmittedBiosCall Protected (firmwareCount+2) before (iretData exited) world after event

theorem admitted_call_erases {Protected : Address → Prop} {count : Nat}
    {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (call : AdmittedBiosCall Protected count before out world after event) :
    BiosMachineCall count before out world after event := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
      exact .run decoded valid (first_iret_body_steps body)
        (first_iret_body_returned body) service vectorMatches

/-- Admission is carried on the SAME trace constructors and interpreter
stopping boundaries. No separate existential trace filter is concealed. -/
inductive AdmittedBiosUntil (Protected : Address → Prop) (halt : State → Prop) :
    Nat → State → State → BiosWorld → BiosWorld → List BiosEvent → Prop where
  | done {st : State} {world : BiosWorld} : halt st →
      AdmittedBiosUntil Protected halt 0 st st world world []
  | cpu {count : Nat} {st middle out : State} {world after : BiosWorld} {events : List BiosEvent} :
      ¬halt st → RuntimeCore.Step st middle → OutsideInterpreterWriteFrame st middle →
      AdmittedBiosUntil Protected halt count middle out world after events →
      AdmittedBiosUntil Protected halt (count+1) st out world after events
  | service {count firmwareCount : Nat} {st middle out : State} {world next after : BiosWorld}
      {event : BiosEvent} {events : List BiosEvent} :
      ¬halt st → AdmittedBiosCall Protected firmwareCount st middle world next event →
      AdmittedBiosUntil Protected halt count middle out next after events →
      AdmittedBiosUntil Protected halt (firmwareCount+count) st out world after (event::events)

theorem admitted_until_erases {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    BiosExecutionUntil halt count before out world after events := by
  induction run with
  | done stopped => exact .done stopped
  | cpu active step frame tail ih => exact .cpu active step ih
  | service active call tail ih => exact .service active (admitted_call_erases call) ih

theorem admitted_until_actual_models {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    BiosExecution count before out world after events ∧ ArchitectureCore.Steps count before out := by
  exact ⟨bios_until_raw (admitted_until_erases run),bios_until_steps (admitted_until_erases run)⟩

/-- Supply for this NEW admitted relation; ordinary local CF witness supply
alone does not establish every admission condition. No instance is provided. -/
structure AdmittedPrintSupply (Compatible : State → BiosWorld → Prop) (Protected : Address → Prop) : Prop where
  next : ∀ (before : State) (world : BiosWorld), Compatible before world →
    RuntimeCodeLoaded before → before.ip=149 → before.segments .cs=0x7c0 →
    before.segments .ss=0x7c0 → 518≤(before.regs .sp).toNat →
    (before.regs .sp).toNat+1<32768 →
    ∃ count out after request,
      AdmittedBiosCall Protected count (putCharRequestState before) out world after (.teletype request)

/-- Visibly admitted contextual Eval FirstReturn goal, not the original unrestricted goal. -/
def AdmittedRuntimeEvalFirstReturnGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (expression environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvalEntry input before limit reserve expression environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∃ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents ∧
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Eval Observed goal, not the original unrestricted goal. -/
def AdmittedRuntimeEvalObservedGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (expression environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvalEntry input before limit reserve expression environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Evlis FirstReturn goal, not the original unrestricted goal. -/
def AdmittedRuntimeEvlisFirstReturnGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvlisEntry input before limit reserve arguments environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∃ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents ∧
      EvlisProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Evlis Observed goal, not the original unrestricted goal. -/
def AdmittedRuntimeEvlisObservedGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvlisEntry input before limit reserve arguments environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      EvlisProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Evcon FirstReturn goal, not the original unrestricted goal. -/
def AdmittedRuntimeEvconFirstReturnGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (clauses environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvconEntry input before limit reserve clauses environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∃ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents ∧
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Evcon Observed goal, not the original unrestricted goal. -/
def AdmittedRuntimeEvconObservedGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (clauses environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvconEntry input before limit reserve clauses environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Apply FirstReturn goal, not the original unrestricted goal. -/
def AdmittedRuntimeApplyFirstReturnGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (function arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeApplyEntry input before limit reserve function arguments environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∃ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents ∧
      ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

/-- Visibly admitted contextual Apply Observed goal, not the original unrestricted goal. -/
def AdmittedRuntimeApplyObservedGoal (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop)
    (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (function arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeApplyEntry input before limit reserve function arguments environment →
    RuntimeRecursiveInvariant input → Compatible before input.eval.world →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ Compatible actual next

end SectorLisp.X86.ContextualFirmwareDesignDraft

namespace SectorLisp.X86.FirmwareCompatibleInstanceDraft

/- Uncompiled constructive local family. No global firmware environment,
physical BIOS, universal ABI preservation, or prefix transport is asserted. -/
def PrintHandlerCompatible (memory : Memory) : Prop :=
  memory (BitVec.ofNat 20 64)=BitVec.ofNat 8 0 ∧
  memory (BitVec.ofNat 20 65)=BitVec.ofNat 8 0 ∧
  memory (BitVec.ofNat 20 66)=BitVec.ofNat 8 0 ∧
  memory (BitVec.ofNat 20 67)=BitVec.ofNat 8 32 ∧
  memory (BitVec.ofNat 20 131072)=BitVec.ofNat 8 207

/-- A State/world-shaped local predicate for contextual contract discussion. -/
def PrintCompatible (st : State) (_world : BiosWorld) : Prop :=
  PrintHandlerCompatible st.memory

private theorem saved_slot_nat {st : State} (layout : InterruptLayout st)
    (distance : Nat) (bound : distance≤6) :
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)).toNat=
      31744+((st.regs .sp).toNat-distance) := by
  rw [layout.ss,physical_boot_toNat,
    word_decrement_toNat (st.regs .sp) distance (by have lower:=layout.lower; omega)]

private theorem store_low {st : State} (layout : InterruptLayout st)
    (memory : Memory) (value : Word) (distance : Nat) (bound : distance≤6)
    (point : Address) (small : point.toNat≤67) :
    write16 memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance))
      value point=memory point := by
  have slot := saved_slot_nat layout distance bound
  have lower := layout.lower
  have upper := layout.upper
  apply write16_interval_frame
    (lower := 31744+((st.regs .sp).toNat-6)) (upper := 31744+(st.regs .sp).toNat+2)
  · rw [slot]; omega
  · rw [slot]; omega
  · rw [slot]; omega
  · exact Or.inl (by omega)

private theorem read_store_low {st : State} (layout : InterruptLayout st)
    (memory : Memory) (value : Word) (distance : Nat) (bound : distance≤6)
    (point : Address) (small : point.toNat≤66) :
    read16 (write16 memory
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)) value) point=
      read16 memory point := by
  have next : (point+1).toNat=point.toNat+1 := address_next_toNat (by omega)
  unfold read16
  rw [store_low layout memory value distance bound point (by omega),
    store_low layout memory value distance bound (point+1) (by rw [next]; omega)]

/-- Actual CS is read after two stores; actual IP after three stores. -/
theorem compatible_interrupt_target {st : State} (layout : InterruptLayout st)
    (compatible : PrintHandlerCompatible st.memory) (image : Word) :
    (interruptData st (BitVec.ofNat 8 16) 2 image).segments .cs=BitVec.ofNat 16 8192 ∧
    (interruptData st (BitVec.ofNat 8 16) 2 image).ip=BitVec.ofNat 16 0 := by
  let flagsMemory := write16 st.memory
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)) image
  let csMemory := write16 flagsMemory
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4)) (st.segments .cs)
  let finalMemory := write16 csMemory
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 6)) (st.ip+BitVec.ofNat 16 2)
  have csRead : read16 csMemory (BitVec.ofNat 20 66)=read16 st.memory (BitVec.ofNat 20 66) := by
    dsimp only [csMemory]
    rw [read_store_low layout flagsMemory (st.segments .cs) 4 (by decide) _ (by decide)]
    dsimp only [flagsMemory]
    exact read_store_low layout st.memory image 2 (by decide) _ (by decide)
  have ipRead : read16 finalMemory (BitVec.ofNat 20 64)=read16 st.memory (BitVec.ofNat 20 64) := by
    dsimp only [finalMemory]
    rw [read_store_low layout csMemory (st.ip+BitVec.ofNat 16 2) 6 (by decide) _ (by decide)]
    dsimp only [csMemory]
    rw [read_store_low layout flagsMemory (st.segments .cs) 4 (by decide) _ (by decide)]
    dsimp only [flagsMemory]
    exact read_store_low layout st.memory image 2 (by decide) _ (by decide)
  change read16 csMemory (BitVec.ofNat 20 66)=BitVec.ofNat 16 8192 ∧
    read16 finalMemory (BitVec.ofNat 20 64)=BitVec.ofNat 16 0
  rw [csRead,ipRead]
  constructor
  · unfold read16
    rw [show (BitVec.ofNat 20 66 : Address)+1=BitVec.ofNat 20 67 from by decide,
      compatible.2.2.1,compatible.2.2.2.1]
    decide
  · unfold read16
    rw [show (BitVec.ofNat 20 64 : Address)+1=BitVec.ofNat 20 65 from by decide,
      compatible.1,compatible.2.1]
    decide

private theorem decode_iret_head (tail : List Nat) :
    ArchitectureCore.decode (207::tail)=some (.iret,1) := by
  cases tail with
  | nil => rfl
  | cons byte rest => rfl

/-- Only the first fetched handler byte matters; other five bytes are free. -/
theorem compatible_interrupt_decode {st : State} (layout : InterruptLayout st)
    (compatible : PrintHandlerCompatible st.memory) (image : Word) :
    ArchitectureCore.decode (fetch (interruptData st (BitVec.ofNat 8 16) 2 image))=
      some (.iret,1) := by
  let entered := interruptData st (BitVec.ofNat 8 16) 2 image
  have target := compatible_interrupt_target layout compatible image
  have handlerFrame : entered.memory (BitVec.ofNat 20 131072)=st.memory (BitVec.ofNat 20 131072) := by
    apply interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image
    exact Or.inr (by have upper:=layout.upper; change 31744+(st.regs .sp).toNat≤131072; omega)
  have handler : entered.memory (physical (entered.segments .cs) entered.ip)=BitVec.ofNat 8 207 := by
    rw [target.1,target.2]
    change entered.memory (BitVec.ofNat 20 131072)=BitVec.ofNat 8 207
    exact handlerFrame.trans compatible.2.2.2.2
  have decoded := decode_iret_head
    ((List.range 5).map fun i => (entered.memory
      (physical (entered.segments .cs) (entered.ip+BitVec.ofNat 16 (i+1)))).toNat)
  change ArchitectureCore.decode
    ((entered.memory (physical (entered.segments .cs) (entered.ip+BitVec.ofNat 16 0))).toNat ::
      ((List.range 5).map fun i => (entered.memory
        (physical (entered.segments .cs) (entered.ip+BitVec.ofNat 16 (i+1)))).toNat))=some (.iret,1)
  rw [show entered.ip+BitVec.ofNat 16 0=entered.ip from by simp,handler]
  exact decoded

/-- Construct one actual zero-body firmware witness at each compatible PRINT
entry. Original interpreter code/IP/CS premises remain explicit scope. -/
theorem compatible_print_local_witness (st : State) (world : BiosWorld)
    (_code : RuntimeCodeLoaded st) (_ip : st.ip=149) (_cs : st.segments .cs=0x7c0)
    (ss : st.segments .ss=0x7c0) (lower : 518≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) (compatible : PrintCompatible st world) :
    Nonempty (TeletypeFirmwareWitness (putCharRequestState st) world) := by
  let before := putCharRequestState st
  let image := encodeFlags before.flags
  let entered := interruptData before (BitVec.ofNat 8 16) 2 image
  have frame := put_char_request_frame st
  have layout : InterruptLayout before := by
    refine ⟨(congrFun frame.2.2.2.1 .ss).trans ss,?_,?_⟩
    · rw [frame.2.2.2.2.2 .sp (by decide)]; exact lower
    · rw [frame.2.2.2.2.2 .sp (by decide)]; exact upper
  have compatibleRequest : PrintHandlerCompatible before.memory := by
    rw [frame.2.2.1]
    exact compatible
  have valid : FlagsImage before.flags image := flags_encode_decode before.flags
  have saved : loadWord entered .ss (entered.regs .sp+4)=image := by
    rw [show (4 : Word)=BitVec.ofNat 16 4 from by decide]
    exact (interrupt_saved_words layout (BitVec.ofNat 8 16) 2 image).2.2
  have abi : PutCharFirmwareFrame before entered image := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    · intro reg apart; rfl
    · intro segment apart
      change (if segment=.cs then _ else before.segments segment)=before.segments segment
      rw [if_neg apart]
    · rw [saved]; exact congrArg (fun f : Flags => f.direction) valid
    · rw [saved]; exact congrArg (fun f : Flags => f.interrupt) valid
    · rw [saved]; exact congrArg (fun f : Flags => f.trap) valid
    · intro point protectedByte
      rfl
  have function : readByteReg entered .ah=BitVec.ofNat 8 14 := by
    change readByteReg before .ah=BitVec.ofNat 8 14
    exact frame.1
  exact ⟨{
    image:=image, firmwareCount:=0, exited:=entered,
    after:={world with teletype:=world.teletype++[teletypeRequest entered]},
    request:=teletypeRequest entered, valid:=valid,
    firmware:=ArchitectureCore.Steps.zero entered,
    returned:=compatible_interrupt_decode layout compatibleRequest image,
    service:=BiosService.teletype world function, abi:=abi }⟩

end SectorLisp.X86.FirmwareCompatibleInstanceDraft

namespace SectorLisp.X86.FirmwareCompatibleInstanceDraft

open ContextualFirmwareDesignDraft

/-- Exactly the five bytes specified by PrintHandlerCompatible. -/
def PrintProtected (point : Address) : Prop :=
  point=BitVec.ofNat 20 64 ∨ point=BitVec.ofNat 20 65 ∨
  point=BitVec.ofNat 20 66 ∨ point=BitVec.ofNat 20 67 ∨
  point=BitVec.ofNat 20 131072

theorem print_protected_outside (point : Address) (protectedByte : PrintProtected point) :
    point.toNat<31744 ∨ 97280≤point.toNat := by
  rcases protectedByte with same | same | same | same | same <;> subst point <;> decide

/-- The world argument is ignored by this five-byte predicate. This proves
transport only under the independently supplied exact protected-byte frame. -/
theorem print_compatible_of_protected_frame {before out : State} {world after : BiosWorld}
    (compatible : PrintCompatible before world)
    (frame : FirmwareByteFrame PrintProtected before out) : PrintCompatible out after := by
  change PrintHandlerCompatible before.memory at compatible
  change PrintHandlerCompatible out.memory
  refine ⟨(frame _ (Or.inl rfl)).trans compatible.1,
    (frame _ (Or.inr (Or.inl rfl))).trans compatible.2.1,
    (frame _ (Or.inr (Or.inr (Or.inl rfl)))).trans compatible.2.2.1,
    (frame _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans compatible.2.2.2.1,
    (frame _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans compatible.2.2.2.2⟩

/-- Concrete guarded transport proposition only. Actual CPU outside-frame
and service protected-frame producers are still assumptions of the interface.
This constructs neither universal ABI preservation nor reader supply. -/
theorem print_compatible_guarded_transport :
    GuardedCompatibleTransport PrintCompatible PrintProtected := by
  refine ⟨print_protected_outside,?_,?_⟩
  · intro before out world compatible actualStep outside
    have bytes : FirmwareByteFrame PrintProtected before out := by
      intro point protectedByte
      exact outside point (print_protected_outside point protectedByte)
    exact print_compatible_of_protected_frame compatible bytes
  · intro count before out world after event compatible layout actualCall bytes
    exact print_compatible_of_protected_frame compatible bytes

end SectorLisp.X86.FirmwareCompatibleInstanceDraft

#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.first_iret_body_steps
#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.first_iret_body_returned
#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.admitted_call_erases
#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.admitted_until_erases
#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.admitted_until_actual_models
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.compatible_interrupt_target
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.compatible_interrupt_decode
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.compatible_print_local_witness
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.print_protected_outside
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.print_compatible_of_protected_frame
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.print_compatible_guarded_transport

namespace SectorLisp.X86.FirmwareCompatibleInstanceDraft

open ContextualFirmwareDesignDraft

/-- UNCOMPILED zero-body candidate at the actual original INT frame. -/
theorem compatible_outer_zero_body {before : State} (layout : InterruptLayout before)
    (compatible : PrintHandlerCompatible before.memory) (image : Word) :
    FirstIretFirmwareBody 0 (interruptData before (BitVec.ofNat 8 16) 2 image)
      (interruptData before (BitVec.ofNat 8 16) 2 image) := by
  exact FirmwareBoundaryDraft.FirmwareUntil.zero _
    (FirmwareBoundaryDraft.outer_boundary_here (compatible_interrupt_decode layout compatible image))

/-- Actual INT saves avoid protected bytes; actual IRET does not write memory. -/
theorem compatible_interrupt_iret_protected_frame {before : State}
    (layout : InterruptLayout before) (image : Word) :
    FirmwareByteFrame PrintProtected before
      (iretData (interruptData before (BitVec.ofNat 8 16) 2 image)) := by
  intro point protectedByte
  change (interruptData before (BitVec.ofNat 8 16) 2 image).memory point=before.memory point
  apply interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image
  rcases print_protected_outside point protectedByte with low | high
  · exact Or.inl (by omega)
  · have upper := layout.upper
    exact Or.inr (by omega)

/-- Construct a particular canonical admitted INT/body/IRET path directly.
No count is inferred from a Nonempty firmware witness or opaque selection. -/
theorem compatible_print_admitted_call (st : State) (world : BiosWorld)
    (code : RuntimeCodeLoaded st) (ip : st.ip=149) (_cs : st.segments .cs=0x7c0)
    (ss : st.segments .ss=0x7c0) (lower : 518≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) (compatible : PrintCompatible st world) :
    ∃ out after request, AdmittedBiosCall PrintProtected 2
      (putCharRequestState st) out world after (.teletype request) := by
  let before := putCharRequestState st
  let image := encodeFlags before.flags
  let entered := interruptData before (BitVec.ofNat 8 16) 2 image
  have frame := put_char_request_frame st
  have layout : InterruptLayout before := by
    refine ⟨(congrFun frame.2.2.2.1 .ss).trans ss,?_,?_⟩
    · rw [frame.2.2.2.2.2 .sp (by decide)]; exact lower
    · rw [frame.2.2.2.2.2 .sp (by decide)]; exact upper
  have compatibleRequest : PrintHandlerCompatible before.memory := by
    rw [frame.2.2.1]
    exact compatible
  have decoded : ArchitectureCore.decode (fetch before)=some (.interrupt (BitVec.ofNat 8 16),2) :=
    (put_char_interrupt_request code ip).1
  have valid : FlagsImage before.flags image := flags_encode_decode before.flags
  have body : FirstIretFirmwareBody 0 entered entered :=
    compatible_outer_zero_body layout compatibleRequest image
  have saved : loadWord entered .ss (entered.regs .sp+4)=image := by
    rw [show (4 : Word)=BitVec.ofNat 16 4 from by decide]
    exact (interrupt_saved_words layout (BitVec.ofNat 8 16) 2 image).2.2
  have abi : PutCharFirmwareFrame before entered image := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    · intro reg apart; rfl
    · intro segment apart
      change (if segment=.cs then _ else before.segments segment)=before.segments segment
      rw [if_neg apart]
    · rw [saved]; exact congrArg (fun f : Flags => f.direction) valid
    · rw [saved]; exact congrArg (fun f : Flags => f.interrupt) valid
    · rw [saved]; exact congrArg (fun f : Flags => f.trap) valid
    · intro point protectedByte
      rfl
  have function : readByteReg entered .ah=BitVec.ofNat 8 14 := by
    change readByteReg before .ah=BitVec.ofNat 8 14
    exact frame.1
  have service : BiosService entered entered world
      {world with teletype:=world.teletype++[teletypeRequest entered]}
      (.teletype (teletypeRequest entered)) := BiosService.teletype world function
  have protectedFrame : FirmwareByteFrame PrintProtected before (iretData entered) :=
    compatible_interrupt_iret_protected_frame layout image
  have call : AdmittedBiosCall PrintProtected (0+2) before (iretData entered) world
      {world with teletype:=world.teletype++[teletypeRequest entered]}
      (.teletype (teletypeRequest entered)) := by
    exact AdmittedBiosCall.run layout decoded valid body service
      (by change BitVec.ofNat 8 16=BitVec.ofNat 8 16; rfl) abi protectedFrame
  exact ⟨iretData entered,{world with teletype:=world.teletype++[teletypeRequest entered]},
    teletypeRequest entered,call⟩

/-- NEW admitted compatible supply only. No unrestricted global environment
or physical hardware termination is inferred. All proofs remain uncompiled. -/
theorem print_compatible_admitted_supply : AdmittedPrintSupply PrintCompatible PrintProtected := by
  refine ⟨?_⟩
  intro before world compatible code ip cs ss lower upper
  obtain ⟨out,after,request,call⟩ :=
    compatible_print_admitted_call before world code ip cs ss lower upper compatible
  exact ⟨2,out,after,request,call⟩

end SectorLisp.X86.FirmwareCompatibleInstanceDraft

#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.compatible_outer_zero_body
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.compatible_interrupt_iret_protected_frame
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.compatible_print_admitted_call
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.print_compatible_admitted_supply

namespace SectorLisp.X86.FirmwareConcretePrintEntryDraft

open FirmwareCompatibleInstanceDraft ContextualFirmwareDesignDraft

/-- UNCOMPILED concrete machine memory. Boot code occupies471 bytes;
IVT64..67 and a single CF handler byte131072 are physically disjoint. -/
def concreteMemory (address : Address) : Byte :=
  if 31744≤address.toNat ∧ address.toNat<31744+471 then
    BitVec.ofNat 8 (binaryByte (address.toNat-31744))
  else if address=BitVec.ofNat 20 67 then BitVec.ofNat 8 32
  else if address=BitVec.ofNat 20 131072 then BitVec.ofNat 8 207
  else BitVec.ofNat 8 0

def concreteState : State where
  regs := fun reg => if reg=.sp then 600 else 0
  segments := fun _ => 0x7c0
  ip := 149
  flags := ⟨false,false,false,false,false,false,false,false,false⟩
  memory := concreteMemory

def concreteWorld : BiosWorld := ⟨[],[]⟩

private theorem list_getD_byte_bound (bytes : List Nat) :
    (∀ byte ∈ bytes, byte<256) → ∀ offset : Nat, (bytes[offset]?).getD 0<256 := by
  induction bytes with
  | nil => intro bounded offset; simp
  | cons head tail ih =>
    intro bounded offset
    cases offset with
    | zero => simpa using bounded head (by simp)
    | succ offset =>
      have tailBound : ∀ byte ∈ tail, byte<256 := by
        intro byte member
        exact bounded byte (by simp [member])
      simpa using ih tailBound offset

private theorem concrete_binary_byte_bound (offset : Nat) : binaryByte offset<256 := by
  unfold binaryByte
  exact list_getD_byte_bound Binary.bytes Binary.byte_range offset

/-- All actual executable addresses avoid every protected override byte. -/
theorem concrete_code_disjoint (offset : Nat) (bounded : offset<471) :
    let point := physical 0x7c0 (BitVec.ofNat 16 offset)
    point.toNat≥31744 ∧ point.toNat<32215 ∧ ¬ PrintProtected point := by
  have offsetNat : (BitVec.ofNat 16 offset).toNat=offset := by
    change offset%65536=offset
    exact Nat.mod_eq_of_lt (by omega)
  have pointNat : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [physical_boot_toNat,offsetNat]
  refine ⟨?_,?_,?_⟩
  · rw [pointNat]
    omega
  · rw [pointNat]
    omega
  · intro protectedByte
    have outside := print_protected_outside _ protectedByte
    rw [pointNat] at outside
    omega

theorem concrete_runtime_code : RuntimeCodeLoaded concreteState := by
  intro offset bounded
  change (concreteMemory (physical 0x7c0 (BitVec.ofNat 16 offset))).toNat=binaryByte offset
  have offsetNat : (BitVec.ofNat 16 offset).toNat=offset := by
    change offset%65536=offset
    exact Nat.mod_eq_of_lt (by omega)
  have pointNat : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [physical_boot_toNat,offsetNat]
  have range : 31744≤(physical 0x7c0 (BitVec.ofNat 16 offset)).toNat ∧
      (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat<31744+471 := by
    rw [pointNat]
    omega
  have index : (physical 0x7c0 (BitVec.ofNat 16 offset)).toNat-31744=offset := by
    rw [pointNat]
    omega
  unfold concreteMemory
  rw [if_pos range,index]
  change binaryByte offset%256=binaryByte offset
  exact Nat.mod_eq_of_lt (concrete_binary_byte_bound offset)

/-- Only finite closed byte equalities use decide. -/
theorem concrete_memory_protected : PrintHandlerCompatible concreteMemory := by
  unfold PrintHandlerCompatible
  decide

theorem concrete_print_compatible (world : BiosWorld) : PrintCompatible concreteState world := by
  change PrintHandlerCompatible concreteMemory
  exact concrete_memory_protected

theorem concrete_print_entry :
    RuntimeCodeLoaded concreteState ∧ concreteState.ip=149 ∧
      concreteState.segments .cs=0x7c0 ∧ concreteState.segments .ss=0x7c0 ∧
      518≤(concreteState.regs .sp).toNat ∧ (concreteState.regs .sp).toNat+1<32768 := by
  refine ⟨concrete_runtime_code,?_,?_,?_,?_,?_⟩ <;> decide

/-- Actual out/world/request are existential conclusions of the admitted call.
This uses neither a desired Lisp endpoint nor an opaque witness count. -/
theorem concrete_admitted_print_call : ∃ out after request,
    AdmittedBiosCall PrintProtected 2 (putCharRequestState concreteState)
      out concreteWorld after (.teletype request) := by
  obtain ⟨code,ip,cs,ss,lower,upper⟩ := concrete_print_entry
  exact compatible_print_admitted_call concreteState concreteWorld code ip cs ss lower upper
    (concrete_print_compatible concreteWorld)

/-- Explicit nonempty local entry family, not a full heap/runtime invariant
or universal firmware environment. All declarations remain uncompiled. -/
theorem concrete_print_family_inhabited : ∃ st : State, ∃ world : BiosWorld,
    RuntimeCodeLoaded st ∧ st.ip=149 ∧ st.segments .cs=0x7c0 ∧ st.segments .ss=0x7c0 ∧
      518≤(st.regs .sp).toNat ∧ (st.regs .sp).toNat+1<32768 ∧ PrintCompatible st world ∧
      ∃ out after request, AdmittedBiosCall PrintProtected 2
        (putCharRequestState st) out world after (.teletype request) := by
  obtain ⟨code,ip,cs,ss,lower,upper⟩ := concrete_print_entry
  exact ⟨concreteState,concreteWorld,code,ip,cs,ss,lower,upper,
    concrete_print_compatible concreteWorld,concrete_admitted_print_call⟩

end SectorLisp.X86.FirmwareConcretePrintEntryDraft

#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_code_disjoint
#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_runtime_code
#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_memory_protected
#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_print_compatible
#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_print_entry
#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_admitted_print_call
#print axioms SectorLisp.X86.FirmwareConcretePrintEntryDraft.concrete_print_family_inhabited

namespace SectorLisp.X86.ContextualFirmwareDesignDraft

/-- UNCOMPILED transport over one actual admitted chunk. Layout and frame
are recovered from the SAME call constructor, not additional hidden guards. -/
theorem admitted_call_compatible {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : GuardedCompatibleTransport Compatible Protected)
    {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (call : AdmittedBiosCall Protected count before out world after event)
    (compatible : Compatible before world) : Compatible out after := by
  have actual := admitted_call_erases call
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
    exact transport.service compatible layout actual frame

/-- Compatibility follows along the SAME admitted path and world changes.
CPU step/write guards and service layout/protected guards remain explicit
inside the trace. This proves neither path existence nor an old-trace converse. -/
theorem admitted_until_compatible {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : GuardedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : AdmittedBiosUntil Protected halt count before out world after events)
    (compatible : Compatible before world) : Compatible out after := by
  revert compatible
  induction run with
  | done stopped =>
    intro compatible
    exact compatible
  | cpu active step frame tail ih =>
    intro compatible
    exact ih (transport.cpu compatible step frame)
  | service active call tail ih =>
    intro compatible
    exact ih (admitted_call_compatible transport call compatible)

/-- Preserve compatibility alongside the unchanged actual count/state/world/
events indices in both execution models. No output endpoint is supplied. -/
theorem admitted_until_compatible_actual_models {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : GuardedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : AdmittedBiosUntil Protected halt count before out world after events)
    (compatible : Compatible before world) :
    Compatible out after ∧ BiosExecution count before out world after events ∧
      ArchitectureCore.Steps count before out := by
  have actual := admitted_until_actual_models run
  exact ⟨admitted_until_compatible transport run compatible,actual.1,actual.2⟩

end SectorLisp.X86.ContextualFirmwareDesignDraft

namespace SectorLisp.X86.FirmwareCompatibleInstanceDraft

open ContextualFirmwareDesignDraft

/-- Concrete five-byte PRINT compatibility, under the admitted path guards.
This does not supply Reader compatibility or unrestricted firmware ABI. -/
theorem print_admitted_until_compatible {halt : State → Prop} {count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil PrintProtected halt count before out world after events)
    (compatible : PrintCompatible before world) : PrintCompatible out after :=
  admitted_until_compatible print_compatible_guarded_transport run compatible

end SectorLisp.X86.FirmwareCompatibleInstanceDraft

#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.admitted_call_compatible
#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.admitted_until_compatible
#print axioms SectorLisp.X86.ContextualFirmwareDesignDraft.admitted_until_compatible_actual_models
#print axioms SectorLisp.X86.FirmwareCompatibleInstanceDraft.print_admitted_until_compatible
