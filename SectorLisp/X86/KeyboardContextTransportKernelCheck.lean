import SectorLisp.X86.KeyboardProgramKernelCheck
import SectorLisp.X86.InterruptFrame
import SectorLisp.X86.ContextualFirmwareKernelCheck
import SectorLisp.X86.CoreControlFlags


namespace SectorLisp.X86.FirmwareKeyboardVectorDraft

open FirmwareKeyboardProgramDraft

/- UNCOMPILED actual INT target proof. Only original interrupt layout and
initial IVT bytes are premises. No service/world/handler trace or Lisp result
is assumed. CS is read after two real stores; IP after three real stores. -/

def KeyboardVectorCompatible (memory : Memory) : Prop :=
  memory (BitVec.ofNat 20 88)=BitVec.ofNat 8 0 ∧
  memory (BitVec.ofNat 20 89)=BitVec.ofNat 8 0 ∧
  memory (BitVec.ofNat 20 90)=BitVec.ofNat 8 0 ∧
  memory (BitVec.ofNat 20 91)=BitVec.ofNat 8 48

private theorem saved_slot_nat {st : State} (layout : InterruptLayout st)
    (distance : Nat) (bound : distance≤6) :
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)).toNat=
      31744+((st.regs .sp).toNat-distance) := by
  rw [layout.ss,physical_boot_toNat,
    word_decrement_toNat (st.regs .sp) distance (by have lower:=layout.lower; omega)]

private theorem store_low {st : State} (layout : InterruptLayout st)
    (memory : Memory) (value : Word) (distance : Nat) (bound : distance≤6)
    (point : Address) (small : point.toNat≤91) :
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
    (point : Address) (small : point.toNat≤90) :
    read16 (write16 memory
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)) value) point=
      read16 memory point := by
  have next : (point+1).toNat=point.toNat+1 := address_next_toNat (by omega)
  unfold read16
  rw [store_low layout memory value distance bound point (by omega),
    store_low layout memory value distance bound (point+1) (by rw [next]; omega)]

/-- Full actual INT memory leaves all low IVT bytes unchanged. -/
theorem keyboard_vector_bytes_survive {before : State} (layout : InterruptLayout before)
    (image : Word) (point : Address) (small : point.toNat≤91) :
    (interruptData before (BitVec.ofNat 8 22) 2 image).memory point=before.memory point := by
  apply interrupt_byte_frame layout (BitVec.ofNat 8 22) 2 image
  exact Or.inl (by have lower := layout.lower; omega)

theorem keyboard_interrupt_target {before : State} (layout : InterruptLayout before)
    (compatible : KeyboardVectorCompatible before.memory) (image : Word) :
    (interruptData before (BitVec.ofNat 8 22) 2 image).segments .cs=BitVec.ofNat 16 12288 ∧
    (interruptData before (BitVec.ofNat 8 22) 2 image).ip=BitVec.ofNat 16 0 := by
  let flagsMemory := write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) image
  let csMemory := write16 flagsMemory
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 4)) (before.segments .cs)
  let finalMemory := write16 csMemory
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 6)) (before.ip+BitVec.ofNat 16 2)
  have csRead : read16 csMemory (BitVec.ofNat 20 90)=read16 before.memory (BitVec.ofNat 20 90) := by
    dsimp only [csMemory]
    rw [read_store_low layout flagsMemory (before.segments .cs) 4 (by decide) _ (by decide)]
    dsimp only [flagsMemory]
    exact read_store_low layout before.memory image 2 (by decide) _ (by decide)
  have ipRead : read16 finalMemory (BitVec.ofNat 20 88)=read16 before.memory (BitVec.ofNat 20 88) := by
    dsimp only [finalMemory]
    rw [read_store_low layout csMemory (before.ip+BitVec.ofNat 16 2) 6 (by decide) _ (by decide)]
    dsimp only [csMemory]
    rw [read_store_low layout flagsMemory (before.segments .cs) 4 (by decide) _ (by decide)]
    dsimp only [flagsMemory]
    exact read_store_low layout before.memory image 2 (by decide) _ (by decide)
  change read16 csMemory (BitVec.ofNat 20 90)=BitVec.ofNat 16 12288 ∧
    read16 finalMemory (BitVec.ofNat 20 88)=BitVec.ofNat 16 0
  rw [csRead,ipRead]
  constructor
  · unfold read16
    rw [show (BitVec.ofNat 20 90 : Address)+1=BitVec.ofNat 20 91 from by decide,
      compatible.2.2.1,compatible.2.2.2]
    decide
  · unfold read16
    rw [show (BitVec.ofNat 20 88 : Address)+1=BitVec.ofNat 20 89 from by decide,
      compatible.1,compatible.2.1]
    decide

/-- The actual target agrees with the sealed program's selected segment. -/
theorem keyboard_interrupt_program_target {before : State} (layout : InterruptLayout before)
    (compatible : KeyboardVectorCompatible before.memory) (image : Word) :
    (interruptData before (BitVec.ofNat 8 22) 2 image).segments .cs=keyboardSegment ∧
    (interruptData before (BitVec.ofNat 8 22) 2 image).ip=BitVec.ofNat 16 0 :=
  keyboard_interrupt_target layout compatible image

end SectorLisp.X86.FirmwareKeyboardVectorDraft

#print axioms SectorLisp.X86.FirmwareKeyboardVectorDraft.keyboard_vector_bytes_survive
#print axioms SectorLisp.X86.FirmwareKeyboardVectorDraft.keyboard_interrupt_target
#print axioms SectorLisp.X86.FirmwareKeyboardVectorDraft.keyboard_interrupt_program_target

namespace SectorLisp.X86.FirmwareKeyboardFetchDraft

open FirmwareKeyboardProgramDraft

-- This is an initial 48-byte memory condition, independent of worlds and queue values.
def handlerByte (offset : Nat) : Nat := (programBytes[offset]?).getD 0

def HandlerCodeLoaded (memory : Memory) : Prop := ∀ offset : Nat,
  offset < programBytes.length →
    (memory (physical keyboardSegment (BitVec.ofNat 16 offset))).toNat = handlerByte offset

theorem handler_loaded_first48 (memory : Memory) :
    HandlerCodeLoaded memory ↔ ∀ offset : Nat, offset < 48 →
      (memory (physical keyboardSegment (BitVec.ofNat 16 offset))).toNat = handlerByte offset := by
  unfold HandlerCodeLoaded
  rw [program_length]

private theorem take_range_six (count : Nat) (bound : count ≤ 6) :
    (List.range 6).take count = List.range count := by
  have alternatives : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨
      count = 4 ∨ count = 5 ∨ count = 6 := by omega
  rcases alternatives with h | h | h | h | h | h | h <;> subst count <;> rfl

-- The explicit zero identity avoids relying on an implicit IP-plus-zero conversion.
theorem handler_ip_add_zero (st : State) :
    st.ip + BitVec.ofNat 16 0 = st.ip := by
  change st.ip + 0 = st.ip
  simp

theorem handler_window_nonwrap (offset count : Nat)
    (bound : offset + count ≤ programBytes.length) : offset + count < 65536 := by
  rw [program_length] at bound
  omega

-- Arbitrary trailing fetch bytes are unrestricted; only the consumed prefix is loaded.
theorem handler_fetch_prefix {st : State} (loaded : HandlerCodeLoaded st.memory)
    (cs : st.segments .cs = keyboardSegment) (offset count : Nat)
    (entry : st.ip = BitVec.ofNat 16 offset) (countBound : count ≤ 6)
    (codeBound : offset + count ≤ programBytes.length) :
    (fetch st).take count =
      (List.range count).map (fun i => handlerByte (offset + i)) := by
  unfold fetch
  rw [← List.map_take, take_range_six count countBound]
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  have address : st.ip + BitVec.ofNat 16 i = BitVec.ofNat 16 (offset + i) := by
    rw [entry]
    exact BitVec.ofNat_add_ofNat offset i
  rw [address, cs]
  exact loaded (offset + i) (by omega)

-- A finite programme identity relates the generic memory interface to the certified sites.
theorem handler_site_range (site : Site) :
    (List.range (siteLength site)).map (fun i => handlerByte (siteOffset site + i)) =
      sitePrefix site := by
  cases site <;> decide

theorem handler_site_fetch_prefix {st : State} (loaded : HandlerCodeLoaded st.memory)
    (cs : st.segments .cs = keyboardSegment) (site : Site)
    (entry : st.ip = BitVec.ofNat 16 (siteOffset site)) :
    (fetch st).take (siteLength site) = sitePrefix site := by
  have consumed := handler_fetch_prefix loaded cs (siteOffset site) (siteLength site)
    entry (site_bounds site).2.1 (site_bounds site).2.2
  rw [handler_site_range] at consumed
  exact consumed

theorem handler_site_decode {st : State} (loaded : HandlerCodeLoaded st.memory)
    (cs : st.segments .cs = keyboardSegment) (site : Site)
    (entry : st.ip = BitVec.ofNat 16 (siteOffset site)) :
    ArchitectureCore.decode (fetch st) = some (siteInstruction site, siteLength site) := by
  have consumed := handler_site_fetch_prefix loaded cs site entry
  have decoded := site_decode site ((fetch st).drop (siteLength site))
  rw [← consumed, List.take_append_drop] at decoded
  exact decoded

theorem handler_first_decode {st : State} (loaded : HandlerCodeLoaded st.memory)
    (cs : st.segments .cs = keyboardSegment) (entry : st.ip = BitVec.ofNat 16 0) :
    ArchitectureCore.decode (fetch st) = some (.base (.base (.incWord .sp)), 1) := by
  exact handler_site_decode loaded cs .inc_sp_0 entry

end SectorLisp.X86.FirmwareKeyboardFetchDraft

#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_loaded_first48
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_ip_add_zero
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_window_nonwrap
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_fetch_prefix
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_site_range
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_site_fetch_prefix
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_site_decode
#print axioms SectorLisp.X86.FirmwareKeyboardFetchDraft.handler_first_decode


namespace SectorLisp.X86.FirmwareDirectionDraft

open ContextualFirmwareDesignDraft

/- UNCOMPILED direction preservation for the current finite instruction model
and the SAME visibly admitted calls. No model extension or new initial-DF
premise is introduced. Arithmetic status flags remain unconstrained here. -/

theorem full_execute_direction (instruction : FullCore.Instruction) (length : Nat) (before : State) :
    (FullCore.execute instruction length before).flags.direction=before.flags.direction := by
  cases instruction with
  | core instruction => exact (core_execute_control_flags instruction length before).1
  | lodsb => exact congrArg (fun flags : Flags => flags.direction) (lodsbData_flags before)
  | lodsw => exact congrArg (fun flags : Flags => flags.direction) (lodswData_flags before)
  | stosb => rfl
  | scasb => rfl
  | scasw => exact (scaswData_control_flags before).1
  | repeCmpsb => exact (repeCmpsbLoop_frame (before.regs .cx).toNat before).2.2.2.1

theorem logic_execute_direction (auxiliary : Bool) (instruction : LogicCore.Instruction)
    (length : Nat) (before : State) :
    (LogicCore.execute auxiliary instruction length before).flags.direction=before.flags.direction := by
  cases instruction with
  | base instruction => exact full_execute_direction instruction length before
  | testWord left right => rfl
  | testByte left right => rfl
  | xorWord destination source => rfl
  | xorByteImmediate destination source => rfl
  | incWord destination => exact (incWordData_control before destination).2.1
  | decWord destination => exact (decWordData_control before destination).2.1

theorem runtime_execute_direction (auxiliary : Bool) (instruction : RuntimeCore.Instruction)
    (length : Nat) (before : State) :
    (RuntimeCore.execute auxiliary instruction length before).flags.direction=before.flags.direction := by
  cases instruction with
  | base instruction => exact logic_execute_direction auxiliary instruction length before
  | moveByte destination source =>
    exact congrArg (fun flags : Flags => flags.direction)
      (byteMoveData_flags before destination (RuntimeCore.readByteSource before source))
  | moveWordImmediate destination value => rfl
  | compareWordImmediate destination value => rfl
  | aluByte operation destination source =>
    exact (byteLocationAluData_control before operation destination
      (RuntimeCore.readByteSource before source)).1
  | jumpRelative displacement => rfl
  | jumpFar offset segment => rfl
  | pushSegment source => rfl
  | popSegment destination => rfl

/-- The exact actual decoder outcome determines its action; no chosen endpoint
or additional code image is assumed by this CPU control-flag theorem. -/
theorem runtime_step_direction {before out : State} (actual : RuntimeCore.Step before out) :
    out.flags.direction=before.flags.direction := by
  obtain ⟨auxiliary,actual⟩ := actual
  cases decoded : RuntimeCore.decode (fetch before) with
  | none => simp only [RuntimeCore.stepWithAuxiliary,decoded] at actual
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    have same : RuntimeCore.execute auxiliary instruction length before=out :=
      Option.some.inj (by simpa only [RuntimeCore.stepWithAuxiliary,decoded] using actual)
    rw [← same]
    exact runtime_execute_direction auxiliary instruction length before

theorem runtime_steps_direction {count : Nat} {before out : State}
    (actual : RuntimeCore.Steps count before out) : out.flags.direction=before.flags.direction := by
  induction actual with
  | zero before => rfl
  | succ action tail ih => exact ih.trans (runtime_step_direction action)

private theorem iret_direction_of_image {before exited : State}
    (direction : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).direction=
      before.flags.direction) : (iretData exited).flags.direction=before.flags.direction := by
  have actualFlags := congrArg (fun flags : Flags => flags.direction)
    (iretData_return_words exited).2.2.1
  rw [← show (4 : Word)=BitVec.ofNat 16 4 from by decide] at actualFlags
  exact actualFlags.trans direction

/-- Actual IRET reads the saved image constrained by the event-selected ABI.
No first-body output, Lisp result, queue value or extra return state is assumed. -/
theorem admitted_call_direction {Protected : Address → Prop} {count : Nat}
    {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (call : AdmittedBiosCall Protected count before out world after event) :
    out.flags.direction=before.flags.direction := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
    cases event with
    | keyboard key => exact iret_direction_of_image abi.direction
    | teletype request => exact iret_direction_of_image abi.direction

/-- All indices and actual transitions are retained by this SAME-trace
induction. This does not assert admission of every unrestricted BIOS run. -/
theorem admitted_until_direction {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (actual : AdmittedBiosUntil Protected halt count before out world after events) :
    out.flags.direction=before.flags.direction := by
  induction actual with
  | done stopped => rfl
  | cpu active step outside tail ih => exact ih.trans (runtime_step_direction step)
  | service active call tail ih => exact ih.trans (admitted_call_direction call)

end SectorLisp.X86.FirmwareDirectionDraft

#print axioms SectorLisp.X86.FirmwareDirectionDraft.full_execute_direction
#print axioms SectorLisp.X86.FirmwareDirectionDraft.logic_execute_direction
#print axioms SectorLisp.X86.FirmwareDirectionDraft.runtime_execute_direction
#print axioms SectorLisp.X86.FirmwareDirectionDraft.runtime_step_direction
#print axioms SectorLisp.X86.FirmwareDirectionDraft.runtime_steps_direction
#print axioms SectorLisp.X86.FirmwareDirectionDraft.admitted_call_direction
#print axioms SectorLisp.X86.FirmwareDirectionDraft.admitted_until_direction


namespace SectorLisp.X86.FirmwareAdmittedTransportDraft

open ContextualFirmwareDesignDraft
open FirmwareCompatibleInstanceDraft

-- New transport retains the SAME admitted service call; the sealed old type is unchanged.
structure AdmittedCompatibleTransport (Compatible : State → BiosWorld → Prop)
    (Protected : Address → Prop) : Prop where
  footprintOutside : ∀ point, Protected point → point.toNat<31744 ∨ 97280≤point.toNat
  cpu : ∀ {before out : State} {world : BiosWorld},
    Compatible before world → RuntimeCore.Step before out →
    OutsideInterpreterWriteFrame before out → Compatible out world
  service : ∀ {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent},
    Compatible before world → AdmittedBiosCall Protected count before out world after event →
    Compatible out after

-- The old stronger obligation implies this admitted one. No converse is asserted.
theorem admitted_transport_of_guarded {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : GuardedCompatibleTransport Compatible Protected) :
    AdmittedCompatibleTransport Compatible Protected := by
  refine ⟨transport.footprintOutside, transport.cpu, ?_⟩
  intro count before out world after event compatible call
  exact admitted_call_compatible transport call compatible

theorem admitted_call_compatible_new {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (call : AdmittedBiosCall Protected count before out world after event)
    (compatible : Compatible before world) : Compatible out after :=
  transport.service compatible call

-- The induction uses the original actual indices and constructor guards.
theorem admitted_until_compatible_new {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : AdmittedCompatibleTransport Compatible Protected)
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
    exact ih (transport.service compatible call)

theorem admitted_until_compatible_models_new {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : AdmittedBiosUntil Protected halt count before out world after events)
    (compatible : Compatible before world) :
    Compatible out after ∧ BiosExecution count before out world after events ∧
      ArchitectureCore.Steps count before out := by
  have actual := admitted_until_actual_models run
  exact ⟨admitted_until_compatible_new transport run compatible, actual.1, actual.2⟩

-- Only the sealed static PRINT instance is transported here.
theorem print_admitted_compatible_transport :
    AdmittedCompatibleTransport PrintCompatible PrintProtected :=
  admitted_transport_of_guarded print_compatible_guarded_transport

theorem print_admitted_until_compatible_new {halt : State → Prop} {count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil PrintProtected halt count before out world after events)
    (compatible : PrintCompatible before world) :
    PrintCompatible out after ∧ BiosExecution count before out world after events ∧
      ArchitectureCore.Steps count before out :=
  admitted_until_compatible_models_new print_admitted_compatible_transport run compatible

end SectorLisp.X86.FirmwareAdmittedTransportDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTransportDraft.admitted_transport_of_guarded
#print axioms SectorLisp.X86.FirmwareAdmittedTransportDraft.admitted_call_compatible_new
#print axioms SectorLisp.X86.FirmwareAdmittedTransportDraft.admitted_until_compatible_new
#print axioms SectorLisp.X86.FirmwareAdmittedTransportDraft.admitted_until_compatible_models_new
#print axioms SectorLisp.X86.FirmwareAdmittedTransportDraft.print_admitted_compatible_transport
#print axioms SectorLisp.X86.FirmwareAdmittedTransportDraft.print_admitted_until_compatible_new
