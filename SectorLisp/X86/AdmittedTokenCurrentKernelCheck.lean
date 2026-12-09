import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.PrintCharacterBios
import SectorLisp.X86.PutCharTraceHeads
import SectorLisp.X86.GetTokenEchoPost
import SectorLisp.X86.PutCharProcedureFrames
import SectorLisp.X86.GetTokenLoopLowerFrame
import SectorLisp.X86.TokenIterationEvents
import SectorLisp.X86.GetTokenScanForward
import SectorLisp.X86.GetTokenProcedureLowerFrame
import SectorLisp.X86.InternCallerGuards




namespace SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Independent environment evidence retains the
actual first outer IRET and protected bytes. Neither witness contains a Lisp
result, interpreter endpoint or desired rendered output. No inhabitant or
physical firmware availability is asserted by these conditional constructors. -/
structure AdmittedKeyboardFirmwareWitness (Protected : Address → Prop) (before : State) (world : BiosWorld) where
  image : Word
  firmwareCount : Nat
  exited : State
  after : BiosWorld
  key : BiosKey
  valid : FlagsImage before.flags image
  body : FirstIretFirmwareBody firmwareCount (interruptData before (BitVec.ofNat 8 22) 2 image) exited
  service : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world after (.keyboard key)
  abi : KeyboardFirmwareFrame before exited image
  frame : FirmwareByteFrame Protected before (iretData exited)

structure AdmittedTeletypeFirmwareWitness (Protected : Address → Prop) (before : State) (world : BiosWorld) where
  image : Word
  firmwareCount : Nat
  exited : State
  after : BiosWorld
  request : TeletypeRequest
  valid : FlagsImage before.flags image
  body : FirstIretFirmwareBody firmwareCount (interruptData before (BitVec.ofNat 8 16) 2 image) exited
  service : BiosService (interruptData before (BitVec.ofNat 8 16) 2 image) exited world after (.teletype request)
  abi : PutCharFirmwareFrame before exited image
  frame : FirmwareByteFrame Protected before (iretData exited)

def AdmittedKeyboardFirmwareWitness.toRawWitness
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedKeyboardFirmwareWitness Protected before world) : KeyboardFirmwareWitness before world :=
  { image := witness.image, firmwareCount := witness.firmwareCount, exited := witness.exited,
    after := witness.after, key := witness.key, valid := witness.valid,
    firmware := first_iret_body_steps witness.body, returned := first_iret_body_returned witness.body,
    service := witness.service, abi := witness.abi }

def AdmittedTeletypeFirmwareWitness.toRawWitness
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedTeletypeFirmwareWitness Protected before world) : TeletypeFirmwareWitness before world :=
  { image := witness.image, firmwareCount := witness.firmwareCount, exited := witness.exited,
    after := witness.after, request := witness.request, valid := witness.valid,
    firmware := first_iret_body_steps witness.body, returned := first_iret_body_returned witness.body,
    service := witness.service, abi := witness.abi }

theorem admitted_keyboard_firmware_witness_call
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedKeyboardFirmwareWitness Protected before world)
    (layout : InterruptLayout before) (code : RuntimeCodeLoaded before) (entry : before.ip=98) :
    AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.keyboard witness.key) ∧
    GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  have call : AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.keyboard witness.key) :=
    .run layout decoded witness.valid witness.body witness.service rfl witness.abi witness.frame
  have actual := keyboard_firmware_witness_execution witness.toRawWitness layout code entry
  exact ⟨call,actual.2.2⟩

theorem admitted_teletype_firmware_witness_call
    {Protected : Address → Prop} {before : State} {world : BiosWorld}
    (witness : AdmittedTeletypeFirmwareWitness Protected before world)
    (layout : InterruptLayout before) (code : RuntimeCodeLoaded before) (entry : before.ip=151) :
    AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.teletype witness.request) ∧
    PutCharBiosPost before (iretData witness.exited) witness.request world witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  have call : AdmittedBiosCall Protected (witness.firmwareCount+2) before (iretData witness.exited)
      world witness.after (.teletype witness.request) :=
    .run layout decoded witness.valid witness.body witness.service rfl witness.abi witness.frame
  have actual := teletype_firmware_witness_execution witness.toRawWitness layout code entry
  exact ⟨call,actual.2.2⟩

/-- A constructed admitted service can be used as a parent prefix without
claiming that the service return is the interpreter's procedure return. -/
theorem admitted_service_call_one_prefix
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (active : ¬halt before) (call : AdmittedBiosCall Protected count before out world after event) :
    AdmittedBiosPrefix Protected halt count before out world after [event] := by
  simpa only [Nat.add_zero] using AdmittedBiosPrefix.service active call (AdmittedBiosPrefix.zero out after)

end SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft

#print axioms SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft.admitted_keyboard_firmware_witness_call
#print axioms SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft.admitted_teletype_firmware_witness_call
#print axioms SectorLisp.X86.FirmwareAdmittedServiceWitnessDraft.admitted_service_call_one_prefix
namespace SectorLisp.X86.FirmwareAdmittedServiceResourceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The independently constructed
admitted service supplies its actual count, world and event. Compatibility
is transported along that same prefix. No interpreter stop is asserted. -/
theorem admitted_service_call_prefix_compatible
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (active : ¬halt before) (initial : Compatible before world)
    (call : AdmittedBiosCall Protected count before out world after event) :
    AdmittedBiosPrefix Protected halt count before out world after [event] ∧
      Compatible out after := by
  have actualPrefix := admitted_service_call_one_prefix active call
  exact ⟨actualPrefix,AdmittedBiosPrefix.compatible transport actualPrefix initial⟩

end SectorLisp.X86.FirmwareAdmittedServiceResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedServiceResourceDraft.admitted_service_call_prefix_compatible
namespace SectorLisp.X86.FirmwareAdmittedServiceObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedServiceWitnessDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Extract admission already carried
by the actual service constructor. This never upgrades a raw execution and
requires no preservation assumption for unrelated raw firmware paths. -/
theorem admitted_service_original_layout
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (call : AdmittedBiosCall Protected count before out world after event) : InterruptLayout before := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame => exact layout

theorem admitted_keyboard_call_actual_witness
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {key : BiosKey}
    (call : AdmittedBiosCall Protected count before out world after (.keyboard key)) :
    ∃ witness : AdmittedKeyboardFirmwareWitness Protected before world,
      count=witness.firmwareCount+2 ∧ out=iretData witness.exited ∧
      after=witness.after ∧ witness.key=key := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
    cases vectorMatches
    refine ⟨{ image := _,firmwareCount := _,exited := _,after := _,key := key,
              valid := valid,body := body,service := service,abi := abi,frame := frame },rfl,rfl,rfl,rfl⟩

theorem admitted_teletype_call_actual_witness
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {request : TeletypeRequest}
    (call : AdmittedBiosCall Protected count before out world after (.teletype request)) :
    ∃ witness : AdmittedTeletypeFirmwareWitness Protected before world,
      count=witness.firmwareCount+2 ∧ out=iretData witness.exited ∧
      after=witness.after ∧ witness.request=request := by
  cases call with
  | run layout decoded valid body service vectorMatches abi frame =>
    cases vectorMatches
    refine ⟨{ image := _,firmwareCount := _,exited := _,after := _,request := request,
              valid := valid,body := body,service := service,abi := abi,frame := frame },rfl,rfl,rfl,rfl⟩

theorem admitted_keyboard_actual_call_post
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {key : BiosKey}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (call : AdmittedBiosCall Protected count before out world after (.keyboard key)) :
    GetTokenKeyboardPost before out key world after := by
  have layout := admitted_service_original_layout call
  obtain ⟨witness,cost,stateSame,worldSame,keySame⟩ := admitted_keyboard_call_actual_witness call
  have post := (admitted_keyboard_firmware_witness_call witness layout code entry).2
  rw [←stateSame,←worldSame,keySame] at post
  exact post

theorem admitted_teletype_actual_call_post
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {request : TeletypeRequest}
    (code : RuntimeCodeLoaded before) (entry : before.ip=151)
    (call : AdmittedBiosCall Protected count before out world after (.teletype request)) :
    PutCharBiosPost before out request world after := by
  have layout := admitted_service_original_layout call
  obtain ⟨witness,cost,stateSame,worldSame,requestSame⟩ := admitted_teletype_call_actual_witness call
  have post := (admitted_teletype_firmware_witness_call witness layout code entry).2
  rw [←stateSame,←worldSame,requestSame] at post
  exact post

end SectorLisp.X86.FirmwareAdmittedServiceObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_service_original_layout
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_keyboard_call_actual_witness
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_teletype_call_actual_witness
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_keyboard_actual_call_post
#print axioms SectorLisp.X86.FirmwareAdmittedServiceObservedDraft.admitted_teletype_actual_call_post
namespace SectorLisp.X86.FirmwareAdmittedInterruptHeadDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY / UNCOMPILED. A decoded INT consumes the original admitted
service and retains the original admitted suffix. RuntimeCore CPU steps
cannot reinterpret this opcode. No firmware availability or chosen endpoint
is added, and no raw tail is upgraded. -/
theorem admitted_until_interrupt_service_head
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {vector : Byte}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
    (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ callCount remaining middle next event tailEvents,
      count=callCount+remaining ∧ events=event::tailEvents ∧
      AdmittedBiosCall Protected callCount before middle world next event ∧
      BiosVectorMatches vector event ∧
      AdmittedBiosUntil Protected halt remaining middle out next after tailEvents := by
  cases run with
  | done stopped => exact False.elim (active stopped)
  | cpu originalActive first frame tail =>
    obtain ⟨auxiliary,transition⟩ := first
    cases recognized : RuntimeCore.decode (fetch before) with
    | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at transition
    | some pair =>
      rcases pair with ⟨instruction,length⟩
      have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
      cases same
  | service originalActive call tail =>
    exact ⟨_,_,_,_,_,_,rfl,rfl,call,
      bios_machine_call_vector decoded (admitted_call_erases call),tail⟩

end SectorLisp.X86.FirmwareAdmittedInterruptHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInterruptHeadDraft.admitted_until_interrupt_service_head
namespace SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedInterruptHeadDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedServiceObservedDraft FirmwareAdmittedServiceResourceDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original admitted interrupt heads
supply their actual firmware witnesses, counts, events, ABI and SAME suffix.
No global preservation contract for unrelated raw BIOS paths is required. -/
theorem admitted_teletype_until_actual_witness
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=151)
    (active : ¬halt before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (witness : AdmittedTeletypeFirmwareWitness Protected before world), ∃ remaining tailEvents,
      count=witness.firmwareCount+2+remaining ∧ events=.teletype witness.request::tailEvents ∧
      AdmittedBiosUntil Protected halt remaining (iretData witness.exited) out witness.after after tailEvents ∧
      PutCharBiosPost before (iretData witness.exited) witness.request world witness.after ∧
      Compatible (iretData witness.exited) witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,cost,eventOrder,call,vectorAgreement,tail⟩ :=
    admitted_until_interrupt_service_head decoded active run
  cases event with
  | keyboard key =>
    have different : BitVec.ofNat 8 16≠BitVec.ofNat 8 22 := by decide
    exact False.elim (different vectorAgreement)
  | teletype request =>
    obtain ⟨witness,witnessCost,witnessState,witnessWorld,witnessPayload⟩ :=
      admitted_teletype_call_actual_witness call
    have post := admitted_teletype_actual_call_post code entry call
    obtain ⟨servicePrefix,compatible⟩ := admitted_service_call_prefix_compatible
      (halt := halt) transport active initial call
    rw [witnessCost] at cost
    rw [←witnessPayload] at eventOrder post
    rw [witnessState,witnessWorld] at tail compatible post
    exact ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩

theorem admitted_keyboard_until_actual_witness
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (active : ¬halt before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (witness : AdmittedKeyboardFirmwareWitness Protected before world), ∃ remaining tailEvents,
      count=witness.firmwareCount+2+remaining ∧ events=.keyboard witness.key::tailEvents ∧
      AdmittedBiosUntil Protected halt remaining (iretData witness.exited) out witness.after after tailEvents ∧
      GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after ∧
      Compatible (iretData witness.exited) witness.after := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,cost,eventOrder,call,vectorAgreement,tail⟩ :=
    admitted_until_interrupt_service_head decoded active run
  cases event with
  | teletype request =>
    have different : BitVec.ofNat 8 22≠BitVec.ofNat 8 16 := by decide
    exact False.elim (different vectorAgreement)
  | keyboard key =>
    obtain ⟨witness,witnessCost,witnessState,witnessWorld,witnessPayload⟩ :=
      admitted_keyboard_call_actual_witness call
    have post := admitted_keyboard_actual_call_post code entry call
    obtain ⟨servicePrefix,compatible⟩ := admitted_service_call_prefix_compatible
      (halt := halt) transport active initial call
    rw [witnessCost] at cost
    rw [←witnessPayload] at eventOrder post
    rw [witnessState,witnessWorld] at tail compatible post
    exact ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft.admitted_teletype_until_actual_witness
#print axioms SectorLisp.X86.FirmwareAdmittedIoObservedHeadDraft.admitted_keyboard_until_actual_witness
namespace SectorLisp.X86.FirmwareAdmittedTokenParentKeyboardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedIoObservedHeadDraft

/- SOURCE_ONLY / UNCOMPILED. The real98 service is extracted from the
original parent-natural-SP trace. Actual firmware witness and full post retain
both parent and IP118 service prefixes; no independent availability input. -/
theorem admitted_token_parent_keyboard_resources_prefixes
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original : State}
    {before out : State} {world after : BiosWorld} {count scratch finish : Nat}
    {events : List BiosEvent} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-6)
    (tableSeparate : finish<(before.regs .sp).toNat-6)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) count before out world after events) :
    ∃ (witness : AdmittedKeyboardFirmwareWitness Protected before world), ∃ remaining tailEvents,
      count=witness.firmwareCount+2+remaining ∧
      events=.keyboard witness.key::tailEvents ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining (iretData witness.exited)
        out witness.after after tailEvents ∧
      GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after ∧
      EvalMemoryRep semantic (iretData witness.exited) ∧
      TokenPrefixRep (iretData witness.exited) scratch token ∧
      SymbolScanRep (iretData witness.exited) 0 records finish ∧
      RuntimeCodeLoaded (iretData witness.exited) ∧
      (∀ point : Address, TokenLowerProtected before point →
        (iretData witness.exited).memory point=before.memory point) ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (witness.firmwareCount+2) before (iretData witness.exited)
        world witness.after [.keyboard witness.key] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (witness.firmwareCount+2) before (iretData witness.exited)
        world witness.after [.keyboard witness.key] ∧
      Compatible (iretData witness.exited) witness.after := by
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := layout.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩ :=
    admitted_keyboard_until_actual_witness (Protected := Protected)
      transport code entry active initial run
  have represented := get_token_keyboard_eval_memory rep layout post fields
  have tokenRep := get_token_keyboard_prefix prefixRep layout post rep.heap.ds high
  have symbols := get_token_keyboard_symbol_scan scan layout post rep.heap.ds tableSeparate
  have loaded := get_token_keyboard_code layout post code cs
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (iretData witness.exited).memory point=before.memory point := by
    intro point protection
    exact get_token_keyboard_lower_frame post protection
  have call := (admitted_keyboard_firmware_witness_call witness layout code entry).1
  have parentPrefix := admitted_service_call_one_prefix
    (halt := fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) active call
  have scannerPrefix := admitted_service_call_one_prefix (halt := fun current => current.ip=118) (by rw [entry]; decide : ¬before.ip=118) call
  exact ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,
    represented,tokenRep,symbols,loaded,lowFrame,parentPrefix,scannerPrefix,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentKeyboardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentKeyboardDraft.admitted_token_parent_keyboard_resources_prefixes
namespace SectorLisp.X86.FirmwareAdmittedCharacterParentTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. The actual character153/155/157/158 heads
consume the original natural-parent trace. Character savedSP=P-4 comes from
CALL102 after the Token savedSP=P-2; native prefixes retain both guards. -/
private theorem fixed_head
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PutCharSite)
    (entry : before.ip=BitVec.ofNat 16 (putCharSiteOffset site))
    (fixed : ∀ auxiliary, RuntimeCore.execute auxiliary (putCharSiteInstruction site)
      (putCharSiteLength site) before=RuntimeCore.execute false (putCharSiteInstruction site)
      (putCharSiteLength site) before)
    (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt
      count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      OutsideInterpreterWriteFrame before (RuntimeCore.execute false
        (putCharSiteInstruction site) (putCharSiteLength site) before) ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) before)
        out world after events := by
  have decoded := put_char_trace_decode code site entry
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ := admitted_until_cpu_choices_head
    (next := fun _ => RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) before)
    (fun auxiliary => by
      simpa [RuntimeCore.stepWithAuxiliary,decoded] using congrArg some (fixed auxiliary)) active run
  exact ⟨remaining,cost,frame,tail⟩

theorem admitted_character_noncr_four_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=153)
    (notCr : readByteReg before .al≠BitVec.ofNat 8 13)
    (layout : InterruptLayout before) (stack : before.regs .sp=original.regs .sp-4)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (putCharReturn before) out world after events ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        4 before (putCharReturn before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        4 before (putCharReturn before) world world [] ∧
      PutCharReturnPost before (putCharReturn before) ∧
      RuntimeCodeLoaded (putCharReturn before) ∧ Compatible (putCharReturn before) world := by
  have dispatch := put_char_dispatch_execution code entry world
  have compareCode : RuntimeCodeLoaded (putCharCompare before) := code
  have compareIp : (putCharCompare before).ip=155 := by
    change before.ip+2=155
    rw [entry]
    rfl
  have exchangeIp : (putCharDispatch before).ip=157 := by
    simpa only [if_neg notCr] using dispatch.2.2.2.1.entry
  have exchangeCode := dispatch.2.2.1
  have retIp : (putCharExchange before).ip=158 := by
    change (putCharDispatch before).ip+1=158
    rw [exchangeIp]
    rfl
  have retCode : RuntimeCodeLoaded (putCharExchange before) := exchangeCode
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := layout.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have a0 : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have compareSp : (putCharCompare before).regs .sp=before.regs .sp := rfl
  have dispatchSp : (putCharDispatch before).regs .sp=before.regs .sp :=
    congrFun dispatch.2.2.2.1.registers .sp
  have exchangeSp : (putCharExchange before).regs .sp=before.regs .sp := by
    change (putCharDispatch before).regs .sp=before.regs .sp
    exact dispatchSp
  have a1 : ¬(original.regs .sp).toNat<((putCharCompare before).regs .sp).toNat := by
    rw [compareSp]
    exact a0
  have a2 : ¬(original.regs .sp).toNat<((putCharDispatch before).regs .sp).toNat := by
    rw [dispatchSp]
    exact a0
  have a3 : ¬(original.regs .sp).toNat<((putCharExchange before).regs .sp).toNat := by
    rw [exchangeSp]
    exact a0
  obtain ⟨c1,e1,f1,t1⟩ := fixed_head code .compare entry (fun _ => rfl) a0 run
  change OutsideInterpreterWriteFrame before (putCharCompare before) at f1
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) c1 (putCharCompare before) out world after events at t1
  obtain ⟨c2,e2,f2,t2⟩ := fixed_head compareCode .branch compareIp (fun _ => rfl) a1 t1
  change OutsideInterpreterWriteFrame (putCharCompare before) (putCharDispatch before) at f2
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) c2 (putCharDispatch before) out world after events at t2
  obtain ⟨c3,e3,f3,t3⟩ := fixed_head exchangeCode .exchange exchangeIp (fun _ => rfl) a2 t2
  change OutsideInterpreterWriteFrame (putCharDispatch before) (putCharExchange before) at f3
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) c3 (putCharExchange before) out world after events at t3
  obtain ⟨remaining,e4,f4,tail⟩ := fixed_head retCode .returned retIp (fun _ => rfl) a3 t3
  change OutsideInterpreterWriteFrame (putCharExchange before) (putCharReturn before) at f4
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining (putCharReturn before) out world after events at tail
  have stepAt : ∀ (st : State) (loaded : RuntimeCodeLoaded st) (site : PutCharSite)
      (ip : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)),
      RuntimeCore.Step st (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st) := by
    intro st loaded site ip
    exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode loaded site ip]⟩
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      4 before (putCharReturn before) world world [] :=
    .cpu a0 (stepAt before code .compare entry) f1
      (.cpu a1 (stepAt _ compareCode .branch compareIp) f2
        (.cpu a2 (stepAt _ exchangeCode .exchange exchangeIp) f3
          (.cpu a3 (stepAt _ retCode .returned retIp) f4 (.zero _ _))))
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      4 before (putCharReturn before) world world [] :=
    .cpu (by rw [entry]; decide) (stepAt before code .compare entry) f1
      (.cpu (by change ¬(putCharCompare before).ip=118; rw [compareIp]; decide) (stepAt _ compareCode .branch compareIp) f2
        (.cpu (by change ¬(putCharDispatch before).ip=118; rw [exchangeIp]; decide) (stepAt _ exchangeCode .exchange exchangeIp) f3
          (.cpu (by change ¬(putCharExchange before).ip=118; rw [retIp]; decide) (stepAt _ retCode .returned retIp) f4 (.zero _ _))))
  have full := put_char_return_execution code entry notCr world
  exact ⟨remaining,by omega,tail,actualPrefix,scannerPrefix,full.2.2.2.1,full.2.2.1,
    actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedCharacterParentTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterParentTailDraft.admitted_character_noncr_four_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterParentNonCrDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedIoObservedHeadDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedCharacterParentTailDraft

/- SOURCE_ONLY / UNCOMPILED. MOV149, actual151 service and native153 tail
consume the SAME original natural-parent trace. All full character fields,
actual service events and dual native prefixes are retained. -/
theorem admitted_character_noncr_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {original before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (notCr : readByteReg before .al≠BitVec.ofNat 8 13)
    (stack : before.regs .sp=original.regs .sp-4) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (witness : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world), ∃
      remaining tailEvents,
      count=witness.firmwareCount+7+remaining ∧
      events=.teletype witness.request::tailEvents ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (putCharReturn (iretData witness.exited)) out witness.after after tailEvents ∧
      PrintCharacterPost context before (putCharReturn (iretData witness.exited)) world witness.after ∧
      witness.request=⟨readByteReg before .al,context.page,context.color⟩ ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
        world witness.after [.teletype witness.request] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
        world witness.after [.teletype witness.request] ∧
      Compatible (putCharReturn (iretData witness.exited)) witness.after := by
  have decoded := put_char_trace_decode code .request entry
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := layout.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨auxiliary,requestCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head
      (next := fun _ => putCharRequestState before)
      (fun auxiliary => by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl) active run
  change OutsideInterpreterWriteFrame before (putCharRequestState before) at firstFrame
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    requestCount (putCharRequestState before) out world after events at firstTail
  have firstStep : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl⟩
  have requestCompatible := transport.cpu initial firstStep firstFrame
  obtain ⟨cpu,bios,requestIp,requestCode,exactCPU⟩ := put_char_entry_execution code entry world
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  have requestActive : ¬(original.regs .sp).toNat<((putCharRequestState before).regs .sp).toNat := by
    rw [requestSp]
    exact active
  obtain ⟨witness,tailCount,tailEvents,serviceCost,eventOrder,serviceTail,biosPost,serviceCompatible⟩ :=
    admitted_teletype_until_actual_witness (Protected := Protected)
      transport requestCode requestIp requestActive requestCompatible firstTail
  have serviceCode := put_char_bios_code requestLayout biosPost requestCode
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceNotCr : readByteReg (iretData witness.exited) .al≠BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact notCr
  have serviceSp : (iretData witness.exited).regs .sp=original.regs .sp-4 :=
    biosPost.stack.trans (requestSp.trans stack)
  have serviceLayout : InterruptLayout (iretData witness.exited) :=
    ⟨(congrFun biosPost.segments .ss).trans requestLayout.ss,
      by rw [biosPost.stack]; exact requestLayout.lower,
      by rw [biosPost.stack]; exact requestLayout.upper⟩
  obtain ⟨remaining,tailCost,tail,actualTail,scannerTail,returnPost,returnCode,compatible⟩ :=
    admitted_character_noncr_four_parent_suffix transport serviceCode biosPost.entry
      serviceNotCr serviceLayout serviceSp serviceCompatible serviceTail
  let rawWitness := witness.toRawWitness
  have calibration := put_char_single_execution code entry cs requestLayout notCr
    rawWitness.valid rawWitness.firmware rawWitness.returned rawWitness.service rawWitness.abi
  have post := print_character_single_post rep notCr calibration.2.2
  have requestSame : witness.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    have request := biosPost.request.trans moved.2.1
    simpa only [teletypeRequest,rep.page,rep.color] using request
  have requestParent : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (putCharRequestState before) world world [] :=
    .cpu active firstStep firstFrame (.zero _ _)
  have requestScanner : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      1 before (putCharRequestState before) world world [] :=
    .cpu (by rw [entry]; decide) firstStep firstFrame (.zero _ _)
  have call := (admitted_teletype_firmware_witness_call witness requestLayout requestCode requestIp).1
  have serviceParent := admitted_service_call_one_prefix
    (halt := fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) requestActive call
  have serviceScanner := admitted_service_call_one_prefix (halt := fun current => current.ip=118)
    (by rw [requestIp]; decide : ¬(putCharRequestState before).ip=118) call
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
      world witness.after [.teletype witness.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      requestParent.append_prefix (serviceParent.append_prefix actualTail)
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      (witness.firmwareCount+7) before (putCharReturn (iretData witness.exited))
      world witness.after [.teletype witness.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      requestScanner.append_prefix (serviceScanner.append_prefix scannerTail)
  exact ⟨witness,remaining,tailEvents,by omega,eventOrder,tail,post,requestSame,
    parentPrefix,scannerPrefix,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCharacterParentNonCrDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterParentNonCrDraft.admitted_character_noncr_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterParentCrPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. Actual153 CMP/155 JE/147 XOR preserve
character savedSP=P-4 throughout the original natural-parent trace. The XOR
auxiliary and both native prefixes are extracted, never re-selected. -/
theorem admitted_cr_three_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original st out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (layout : InterruptLayout st) (stack : st.regs .sp=original.regs .sp-4)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count st out world after events) :
    ∃ auxiliary remaining,
      count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (putLfState auxiliary (putCharDispatch st)) out world after events ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        3 st (putLfState auxiliary (putCharDispatch st)) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        3 st (putLfState auxiliary (putCharDispatch st)) world world [] ∧
      Compatible (putLfState auxiliary (putCharDispatch st)) world ∧
      RuntimeCodeLoaded (putLfState auxiliary (putCharDispatch st)) ∧
      (putLfState auxiliary (putCharDispatch st)).ip=149 ∧
      readByteReg (putLfState auxiliary (putCharDispatch st)) .al=BitVec.ofNat 8 10 ∧
      (putLfState auxiliary (putCharDispatch st)).regs .sp=st.regs .sp := by
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := layout.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have active : ¬(original.regs .sp).toNat<(st.regs .sp).toNat := by omega
  have compareCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (putCharCompare st) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode code .compare entry]
    rfl
  obtain ⟨compareAux,compareCount,compareCost,compareFrame,compareTail⟩ :=
    admitted_until_cpu_choices_head compareCert active run
  have compareCompatible := transport.cpu initial ⟨compareAux,compareCert compareAux⟩ compareFrame
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareIp : (putCharCompare st).ip=155 := by
    change st.ip+2=155
    rw [entry]
    rfl
  have compareSp : (putCharCompare st).regs .sp=st.regs .sp := rfl
  have compareActive : ¬(original.regs .sp).toNat<((putCharCompare st).regs .sp).toNat := by
    rw [compareSp]
    exact active
  have branchCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (putCharCompare st)=
      some (putCharDispatch st) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode compareCode .branch compareIp]
    rfl
  obtain ⟨branchAux,branchCount,branchCost,branchFrame,branchTail⟩ :=
    admitted_until_cpu_choices_head branchCert
      compareActive compareTail
  have dispatchCompatible := transport.cpu compareCompatible ⟨branchAux,branchCert branchAux⟩ branchFrame
  have dispatch := put_char_dispatch_execution code entry world
  have dispatchFrame := dispatch.2.2.2.1
  have dispatchSp : (putCharDispatch st).regs .sp=st.regs .sp := congrFun dispatchFrame.registers .sp
  have lfIp : (putCharDispatch st).ip=147 := by simpa only [if_pos cr] using dispatchFrame.entry
  have lfCr : readByteReg (putCharDispatch st) .al=BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [dispatchFrame.registers]
    exact cr
  have dispatchActive : ¬(original.regs .sp).toNat<((putCharDispatch st).regs .sp).toNat := by
    rw [dispatchSp]
    exact active
  have xorCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (putCharDispatch st)=
      some (putLfState auxiliary (putCharDispatch st)) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode dispatch.2.2.1 .lf lfIp]
    rfl
  obtain ⟨auxiliary,remaining,xorCost,xorFrame,tail⟩ :=
    admitted_until_cpu_choices_head xorCert
      dispatchActive branchTail
  have compatible := transport.cpu dispatchCompatible ⟨auxiliary,xorCert auxiliary⟩ xorFrame
  have lf := (put_lf_execution dispatch.2.2.1 lfIp world).1 auxiliary
  have lfFrame := put_lf_frame (putCharDispatch st) auxiliary
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      3 st (putLfState auxiliary (putCharDispatch st)) world world [] :=
    .cpu active ⟨compareAux,compareCert compareAux⟩ compareFrame
      (.cpu compareActive ⟨branchAux,branchCert branchAux⟩ branchFrame
        (.cpu dispatchActive ⟨auxiliary,xorCert auxiliary⟩ xorFrame (.zero _ _)))
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      3 st (putLfState auxiliary (putCharDispatch st)) world world [] :=
    .cpu (by rw [entry]; decide) ⟨compareAux,compareCert compareAux⟩ compareFrame
      (.cpu (by change ¬(putCharCompare st).ip=118; rw [compareIp]; decide) ⟨branchAux,branchCert branchAux⟩ branchFrame
        (.cpu (by rw [lfIp]; decide) ⟨auxiliary,xorCert auxiliary⟩ xorFrame (.zero _ _)))
  exact ⟨auxiliary,remaining,by omega,tail,parentPrefix,scannerPrefix,compatible,lf.2.2.2,lf.2.2.1,
    (put_lf_character auxiliary lfCr).1,
    (lfFrame.2.2.1 .sp (by decide)).trans dispatchSp⟩

end SectorLisp.X86.FirmwareAdmittedCharacterParentCrPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterParentCrPrefixDraft.admitted_cr_three_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterParentCrDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedIoObservedHeadDraft FirmwareAdmittedServiceWitnessDraft
open FirmwareAdmittedCharacterParentCrPrefixDraft FirmwareAdmittedCharacterParentNonCrDraft

/- SOURCE_ONLY / UNCOMPILED. Two actual151 services and the actual147 XOR
are extracted from the original natural-parent trace. Independent availability,
chosen return state/count and raw firmware environment are not premises. -/
theorem admitted_character_cr_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {original before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (cr : readByteReg before .al=BitVec.ofNat 8 13)
    (stack : before.regs .sp=original.regs .sp-4) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (first : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world)
      (auxiliary : Bool)
      (second : AdmittedTeletypeFirmwareWitness Protected
        (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after), ∃
      remaining lastEvents,
      count=first.firmwareCount+second.firmwareCount+13+remaining ∧
      events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)++lastEvents ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (putCharReturn (iretData second.exited)) out second.after after lastEvents ∧
      PrintCharacterPost context before (putCharReturn (iretData second.exited)) world second.after ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
        world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
        world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      Compatible (putCharReturn (iretData second.exited)) second.after := by
  have decoded := put_char_trace_decode code .request entry
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := layout.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨auxiliary,requestCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head
      (next := fun _ => putCharRequestState before)
      (fun auxiliary => by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl) active run
  change OutsideInterpreterWriteFrame before (putCharRequestState before) at firstFrame
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    requestCount (putCharRequestState before) out world after events at firstTail
  have firstStep : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl⟩
  have requestCompatible := transport.cpu initial firstStep firstFrame
  obtain ⟨cpu,bios,requestIp,requestCode,exactCPU⟩ := put_char_entry_execution code entry world
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  have requestActive : ¬(original.regs .sp).toNat<((putCharRequestState before).regs .sp).toNat := by
    rw [requestSp]
    exact active
  obtain ⟨first,tailCount,tailEvents,serviceCost,eventOrder,serviceTail,biosPost,serviceCompatible⟩ :=
    admitted_teletype_until_actual_witness (Protected := Protected)
      transport requestCode requestIp requestActive requestCompatible firstTail
  have serviceCode := put_char_bios_code requestLayout biosPost requestCode
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceCr : readByteReg (iretData first.exited) .al=BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact cr
  have serviceSp : (iretData first.exited).regs .sp=original.regs .sp-4 :=
    biosPost.stack.trans (requestSp.trans stack)
  have serviceLayout : InterruptLayout (iretData first.exited) :=
    ⟨(congrFun biosPost.segments .ss).trans requestLayout.ss,
      by rw [biosPost.stack]; exact requestLayout.lower,
      by rw [biosPost.stack]; exact requestLayout.upper⟩
  obtain ⟨auxiliary,lfCount,dispatchCost,lfTail,crParent,crScanner,lfCompatible,lfCode,lfIp,lfCharacter,lfSp⟩ :=
    admitted_cr_three_parent_suffix transport serviceCode biosPost.entry serviceCr
      serviceLayout serviceSp serviceCompatible serviceTail
  let rawFirst := first.toRawWitness
  have originalPrefix := put_char_cr_prefix_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
  have prefixPost : PutCharCrPrefixPost before (putCharLfStart auxiliary first.exited)
      first.request world first.after := originalPrefix.2.2
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun prefixPost.segments .ss).trans layout.ss,
      by rw [prefixPost.stack]; exact layout.lower,
      by rw [prefixPost.stack]; exact layout.upper⟩
  have lfCs : (putCharLfStart auxiliary first.exited).segments .cs=0x7c0 := by
    rw [prefixPost.segments]
    exact cs
  have bx : (putCharLfStart auxiliary first.exited).regs .bx=before.regs .bx :=
    prefixPost.registers .bx (by decide)
  have lfRep : PrintContextRep context (putCharLfStart auxiliary first.exited) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color
  have lfNotCr : readByteReg (putCharLfStart auxiliary first.exited) .al≠BitVec.ofNat 8 13 := by
    rw [prefixPost.character]
    decide
  have lfSaved : (putCharLfStart auxiliary first.exited).regs .sp=original.regs .sp-4 :=
    prefixPost.stack.trans stack
  obtain ⟨second,remaining,lastEvents,secondCost,secondEvents,tail,secondPost,secondRequest,
      secondParent,secondScanner,compatible⟩ :=
    admitted_character_noncr_parent_suffix (Protected := Protected)
      transport lfCode lfIp lfLayout lfCs lfRep lfNotCr lfSaved lfCompatible lfTail
  have firstRequest : first.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    simpa only [teletypeRequest,rep.page,rep.color] using prefixPost.request
  have canonicalEvents : events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)++lastEvents := by
    rw [secondEvents,firstRequest,secondRequest] at eventOrder
    simpa only [lfCharacter,characterRequests,if_pos cr,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using eventOrder
  let rawSecond := second.toRawWitness
  have calibration := put_char_cr_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
    rawSecond.valid rawSecond.firmware rawSecond.returned rawSecond.service rawSecond.abi
  have post := print_character_cr_post rep cr prefixPost.character calibration.2.2
  have requestParent : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (putCharRequestState before) world world [] :=
    .cpu active firstStep firstFrame (.zero _ _)
  have requestScanner : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      1 before (putCharRequestState before) world world [] :=
    .cpu (by rw [entry]; decide) firstStep firstFrame (.zero _ _)
  have call := (admitted_teletype_firmware_witness_call first requestLayout requestCode requestIp).1
  have serviceParent := admitted_service_call_one_prefix
    (halt := fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) requestActive call
  have serviceScanner := admitted_service_call_one_prefix (halt := fun current => current.ip=118)
    (by rw [requestIp]; decide : ¬(putCharRequestState before).ip=118) call
  have prefixEvents : [.teletype first.request]++[.teletype second.request]=
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    rw [firstRequest,secondRequest]
    simp only [lfCharacter,characterRequests,if_pos cr,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
      world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    have joined := requestParent.append_prefix
      (serviceParent.append_prefix (crParent.append_prefix secondParent))
    simpa [prefixEvents,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      (first.firmwareCount+second.firmwareCount+13) before (putCharReturn (iretData second.exited))
      world second.after ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    have joined := requestScanner.append_prefix
      (serviceScanner.append_prefix (crScanner.append_prefix secondScanner))
    simpa [prefixEvents,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  exact ⟨first,auxiliary,second,remaining,lastEvents,by omega,canonicalEvents,tail,post,
    parentPrefix,scannerPrefix,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCharacterParentCrDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterParentCrDraft.admitted_character_cr_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterParentDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedCharacterParentNonCrDraft FirmwareAdmittedCharacterParentCrDraft

/- SOURCE_ONLY / UNCOMPILED. Both actual character paths retain the same
original natural-parent halt, canonical events and dual native prefixes. -/
theorem admitted_character_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {original before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (stack : before.regs .sp=original.regs .sp-4) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ consumed returned middleWorld remaining tailEvents,
      count=consumed+remaining ∧
      events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        returned out middleWorld after tailEvents ∧
      PrintCharacterPost context before returned world middleWorld ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        consumed before returned world middleWorld
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        consumed before returned world middleWorld
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      Compatible returned middleWorld := by
  by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,remaining,tailEvents,cost,eventOrder,tail,post,parentPrefix,scannerPrefix,compatible⟩ :=
      admitted_character_cr_parent_suffix (Protected := Protected)
        transport code entry layout cs rep cr stack initial run
    exact ⟨first.firmwareCount+second.firmwareCount+13,_,second.after,remaining,tailEvents,
      cost,eventOrder,tail,post,parentPrefix,scannerPrefix,compatible⟩
  · obtain ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,request,parentPrefix,scannerPrefix,compatible⟩ :=
      admitted_character_noncr_parent_suffix (Protected := Protected)
        transport code entry layout cs rep cr stack initial run
    refine ⟨witness.firmwareCount+7,_,witness.after,remaining,tailEvents,cost,?_,tail,post,?_,?_,compatible⟩
    · simpa only [characterRequests,if_neg cr,List.map_cons,List.map_nil,request,
      List.cons_append,List.nil_append] using eventOrder
    · simpa only [characterRequests,if_neg cr,List.map_cons,List.map_nil,request,
        List.cons_append,List.nil_append] using parentPrefix
    · simpa only [characterRequests,if_neg cr,List.map_cons,List.map_nil,request,
        List.cons_append,List.nil_append] using scannerPrefix

end SectorLisp.X86.FirmwareAdmittedCharacterParentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterParentDraft.admitted_character_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenParentEchoEntryDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. ActualMOV100 andCALL102 consume the original
parent trace. The native saved105, characterSP=P-4 and both prefix guards are
computed from real steps, with no character-success/frame/endpoint input. -/
theorem admitted_token_parent_echo_two_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (getTokenEchoCall before) out world after events ∧
      MachineHeap (getTokenEchoCall before) heap next ∧
      RuntimeCodeLoaded (getTokenEchoCall before) ∧
      (getTokenEchoCall before).ip=149 ∧
      loadWord (getTokenEchoCall before) .ss ((getTokenEchoCall before).regs .sp)=105 ∧
      OutsideInterpreterWriteFrame before (getTokenCache before) ∧
      OutsideInterpreterWriteFrame (getTokenCache before) (getTokenEchoCall before) ∧
      (getTokenEchoCall before).regs .sp=original.regs .sp-4 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (getTokenEchoCall before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        2 before (getTokenEchoCall before) world world [] ∧
      Compatible (getTokenEchoCall before) world := by
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨cacheAux,cacheCount,cacheCost,cacheFrame,cacheTail⟩ :=
    admitted_until_cpu_choices_head (fun auxiliary => get_token_site_step code .cache entry auxiliary) active run
  have cacheFixed : RuntimeCore.execute cacheAux (getTokenSiteInstruction .cache)
      (getTokenSiteLength .cache) before=getTokenCache before := rfl
  rw [cacheFixed] at cacheFrame cacheTail
  have cacheCode : RuntimeCodeLoaded (getTokenCache before) := code
  have cacheIp : (getTokenCache before).ip=102 := by
    change before.ip+2=102
    rw [entry]
    rfl
  have cacheSp : (getTokenCache before).regs .sp=before.regs .sp := rfl
  have cacheActive : ¬(original.regs .sp).toNat<((getTokenCache before).regs .sp).toNat := by
    rw [cacheSp]
    exact active
  obtain ⟨callAux,remaining,callCost,callFrame,tail⟩ :=
    admitted_until_cpu_choices_head
      (fun auxiliary => get_token_site_step cacheCode .echo cacheIp auxiliary) cacheActive cacheTail
  have callFixed : RuntimeCore.execute callAux (getTokenSiteInstruction .echo)
      (getTokenSiteLength .echo) (getTokenCache before)=getTokenEchoCall before := rfl
  rw [callFixed] at callFrame tail
  have cacheStep : RuntimeCore.Step before (getTokenCache before) := by
    exact ⟨cacheAux,by simpa only [cacheFixed] using get_token_site_step code .cache entry cacheAux⟩
  have callStep : RuntimeCore.Step (getTokenCache before) (getTokenEchoCall before) := by
    exact ⟨callAux,by simpa only [callFixed] using get_token_site_step cacheCode .echo cacheIp callAux⟩
  have cacheCompatible := transport.cpu initial cacheStep cacheFrame
  have compatible := transport.cpu cacheCompatible callStep callFrame
  have full := get_token_echo_prelude_execution rep code entry cs ss lower upper world
  have calledStack : (getTokenEchoCall before).regs .sp=original.regs .sp-4 := by
    rw [(get_token_echo_registers before).1,stack]
    apply BitVec.eq_of_toNat_eq
    have bound := (original.regs .sp).isLt
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
      show (4 : Word).toNat=4 from by decide]
    omega
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (getTokenEchoCall before) world world [] :=
    .cpu active cacheStep cacheFrame (.cpu cacheActive callStep callFrame (.zero _ _))
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      2 before (getTokenEchoCall before) world world [] :=
    .cpu (by rw [entry]; decide) cacheStep cacheFrame
      (.cpu (by rw [cacheIp]; decide) callStep callFrame (.zero _ _))
  exact ⟨remaining,by omega,tail,full.2.2.1,full.2.2.2.1,
    full.2.2.2.2.1,get_token_echo_return_word entry,cacheFrame,callFrame,calledStack,parentPrefix,scannerPrefix,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentEchoEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentEchoEntryDraft.admitted_token_parent_echo_two_entry
namespace SectorLisp.X86.FirmwareAdmittedTokenEchoPostDraft

open AssemblyPrinter

/- SOURCE_ONLY / UNCOMPILED. Pure composition after an actual character
post is obtained; the constructive consumer supplies that post internally. -/
theorem token_echo_full_post_of_actual_character
    {semantic : AssemblyLisp.EvalState} {before out : State} {world after : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)} {context : PrintContext}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (post : PrintCharacterPost context (getTokenEchoCall before) out world after) :
    GetTokenEchoPost semantic before out scratch token records finish := by
  have registers := get_token_echo_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := by
    have encoded : (2 : Word)=BitVec.ofNat 16 2 := by decide
    rw [encoded]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall before) :=
    ⟨(congrFun registers.2.2.2.1 .ss).trans ss,
      by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have frame : PutCharProcedureFrame (getTokenEchoCall before) out :=
    ⟨post.segments,post.registers,post.direction,post.interrupt,post.trap,post.bytes⟩
  have calledRep := get_token_echo_eval_memory rep code entry cs ss (by omega) upper
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have calledFields : ∀ symbol car cdr, (getTokenEchoState semantic before).atomicFields symbol=some (car,cdr) →
      symbol+3<((getTokenEchoCall before).regs .sp).toNat-6 := by
    intro symbol car cdr defined
    have extent := fields symbol car cdr defined
    rw [registers.1,decrement]
    omega
  have fullRep := put_char_procedure_eval_memory calledRep layout frame calledFields
  have calledPrefix := get_token_echo_prefix prefixRep entry rep.heap.ds ss (by omega) upper high
  have fullPrefix := put_char_procedure_prefix calledPrefix layout frame calledRep.heap.ds high
  have calledScan := get_token_echo_symbol_scan scan entry rep.heap.ds ss (by omega) upper (by omega)
  have fullScan := put_char_procedure_symbol_scan calledScan layout frame calledRep.heap.ds
    (by rw [registers.1,decrement]; omega)
  have calledAl : readByteReg (getTokenEchoCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false]
    rw [registers.2.2.1 .ax (by decide) (by decide)]
  have oldAx : out.regs .ax=before.regs .dx := by
    have same := congrArg PrintRegisters.ax post.pair
    change out.regs .ax=(getTokenEchoCall before).regs .dx at same
    exact same.trans (registers.2.2.1 .dx (by decide) (by decide))
  have oldCharacter : readByteReg out .al=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false]
    rw [oldAx]
  have newDx : out.regs .dx=BitVec.ofNat 16
      (3584+(if readByteReg before .al=BitVec.ofNat 8 13 then 10 else (readByteReg before .al).toNat)) := by
    have same := congrArg PrintRegisters.dx post.pair
    change out.regs .dx=BitVec.ofNat 16
      (3584+(if readByteReg (getTokenEchoCall before) .al=BitVec.ofNat 8 13 then 10 else
        (readByteReg (getTokenEchoCall before) .al).toNat)) at same
    rw [calledAl] at same
    exact same
  have newCharacter : readByteReg out .dl=normalizeEchoByte (readByteReg before .al) := by
    conv =>
      lhs
      simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false,Nat.div_one]
    rw [newDx]
    by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
    · simp only [normalizeEchoByte,if_pos cr]
      decide
    · simp only [normalizeEchoByte,if_neg cr,BitVec.toNat_ofNat]
      have byteBound := (readByteReg before .al).isLt
      rw [Nat.mod_eq_of_lt (by omega : 3584+(readByteReg before .al).toNat<65536)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
  have stack : out.regs .sp=before.regs .sp := by
    rw [post.stack,registers.1]
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub]
    omega
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact (put_char_procedure_caller_word layout frame (offset := offset)
      (by rw [registers.1,decrement]; omega) bounded).trans
      (get_token_echo_caller_word entry ss (by omega) upper above bounded)
  exact ⟨post.returned.trans (get_token_echo_return_word entry),fullRep,fullPrefix,fullScan,post.code,
    (post.registers .bp (by decide) (by decide) (by decide)).trans registers.2.1,stack,
    oldCharacter,newCharacter,post.segments.trans registers.2.2.2.1,
    (fun reg notAx notDx notSp notBp => (post.registers reg notAx notDx notSp).trans
      (registers.2.2.1 reg notSp notBp)),
    post.direction.trans (congrArg (fun flags => flags.direction) registers.2.2.2.2),
    post.interrupt.trans (congrArg (fun flags => flags.interrupt) registers.2.2.2.2),
    post.trap.trans (congrArg (fun flags => flags.trap) registers.2.2.2.2),caller⟩

end SectorLisp.X86.FirmwareAdmittedTokenEchoPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoPostDraft.token_echo_full_post_of_actual_character
namespace SectorLisp.X86.FirmwareAdmittedTokenEchoLowerPostDraft

open AssemblyPrinter

/- SOURCE_ONLY / UNCOMPILED. This calibrates the SAME actual character post
produced by the admitted constructor. No raw firmware environment, successful
reader or extra spare-byte premise is supplied. -/
theorem token_echo_lower_frame_of_actual_character_post
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    (entry : before.ip=100) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (post : PrintCharacterPost context (getTokenEchoCall before) out world after)
    {point : Address} (protection : TokenLowerProtected before point) :
    out.memory point=before.memory point := by
  have registers := get_token_echo_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have protectedCall : PutCharBootProtected (getTokenEchoCall before) point := by
    refine ⟨protection.1,protection.2.1,Or.inl ?_⟩
    rw [registers.1,decrement]
    have below := protection.2.2
    omega
  have callByte : (getTokenEchoCall before).memory point=before.memory point :=
    get_token_echo_byte_frame entry ss (by omega) upper
      (Or.inl (by have below := protection.2.2; omega))
  exact (post.bytes point protectedCall).trans callByte

end SectorLisp.X86.FirmwareAdmittedTokenEchoLowerPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoLowerPostDraft.token_echo_lower_frame_of_actual_character_post
namespace SectorLisp.X86.FirmwareAdmittedTokenParentEchoResourcesDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedTokenParentEchoEntryDraft FirmwareAdmittedCharacterParentDraft
open FirmwareAdmittedTokenEchoPostDraft FirmwareAdmittedTokenEchoLowerPostDraft

/- SOURCE_ONLY / UNCOMPILED. ActualMOV100/CALL102 and both actual149
character paths retain the original natural-parent suffix. Every full EchoPost
field, original low byte and both guarded prefixes are internally derived. -/
theorem admitted_token_parent_echo_full_lower_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State} {world after : BiosWorld}
    {count scratch finish : Nat} {events : List BiosEvent}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ consumed returned middleWorld remaining tailEvents,
      count=(2+consumed)+remaining ∧
      events=((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩
        (readByteReg before .al)).map BiosEvent.teletype)++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        returned out middleWorld after tailEvents ∧
      GetTokenEchoPost semantic before returned scratch token records finish ∧
      middleWorld.keys=world.keys ∧
      middleWorld.teletype=world.teletype++characterRequests
        ⟨readByteReg before .bh,readByteReg before .bl⟩ (readByteReg before .al) ∧
      (∀ point : Address, TokenLowerProtected before point → returned.memory point=before.memory point) ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (2+consumed) before returned world middleWorld
        ((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩
          (readByteReg before .al)).map BiosEvent.teletype) ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (2+consumed) before returned world middleWorld
        ((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩
          (readByteReg before .al)).map BiosEvent.teletype) ∧
      Compatible returned middleWorld := by
  obtain ⟨childCount,firstCost,childTail,calledHeap,calledCode,calledIp,saved,cacheFrame,callFrame,calledStack,frontParent,frontScanner,calledCompatible⟩ :=
    admitted_token_parent_echo_two_entry transport rep.heap code entry cs ss (by omega) upper stack initial run
  have registers := get_token_echo_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledLayout : InterruptLayout (getTokenEchoCall before) :=
    ⟨(congrFun registers.2.2.2.1 .ss).trans ss,
      by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledCs := (congrFun registers.2.2.2.1 .cs).trans cs
  let context : PrintContext := ⟨readByteReg before .bh,readByteReg before .bl⟩
  have calledBx : (getTokenEchoCall before).regs .bx=before.regs .bx :=
    registers.2.2.1 .bx (by decide) (by decide)
  have contextRep : PrintContextRep context (getTokenEchoCall before) := by
    constructor <;> simp only [context,readByteReg,byteRegWord,byteRegHigh,calledBx]
  obtain ⟨consumed,returned,middleWorld,remaining,tailEvents,childCost,eventOrder,tail,characterPost,characterParent,characterScanner,compatible⟩ :=
    admitted_character_parent_suffix (Protected := Protected)
      transport calledCode calledIp calledLayout calledCs contextRep calledStack calledCompatible childTail
  have fullPost := token_echo_full_post_of_actual_character rep prefixRep scan high code entry cs ss lower upper
    fields tableSeparate characterPost
  have calledAl : readByteReg (getTokenEchoCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false]
    rw [registers.2.2.1 .ax (by decide) (by decide)]
  have output := characterPost.teletype
  rw [calledAl] at eventOrder output
  have lowFrame : ∀ point : Address, TokenLowerProtected before point → returned.memory point=before.memory point := by
    intro point protection
    exact token_echo_lower_frame_of_actual_character_post entry ss lower upper characterPost protection
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (2+consumed) before returned world middleWorld
      ((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩
        (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,context,calledAl] using frontParent.append_prefix characterParent
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      (2+consumed) before returned world middleWorld
      ((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩
        (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,context,calledAl] using frontScanner.append_prefix characterScanner
  exact ⟨consumed,returned,middleWorld,remaining,tailEvents,by omega,
    by simpa only [context] using eventOrder,tail,fullPost,characterPost.queue,
    by simpa only [context] using output,lowFrame,parentPrefix,scannerPrefix,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentEchoResourcesDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentEchoResourcesDraft.admitted_token_parent_echo_full_lower_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenParentDecisionStageDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. Each actual native CMP/Jcc pair consumes
original-parent natural-SP Until, retaining its native parent and IP118
prefixes. Guards come from savedSP and actual SP-readonly instructions. -/
theorem admitted_token_parent_decision_stage_two_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {original before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (stage : TokenDecisionStage) (code : RuntimeCodeLoaded before)
    (entry : before.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage)))
    (upper : (before.regs .sp).toNat+1<32768)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (tokenStageJump stage before) out world after events ∧
      RuntimeCodeLoaded (tokenStageJump stage before) ∧
      TokenDecisionStagePost stage before (tokenStageJump stage before) ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (tokenStageJump stage before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        2 before (tokenStageJump stage before) world world [] ∧
      Compatible (tokenStageJump stage before) world := by
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage before) := by
    cases stage <;> exact code
  have compareIp : (tokenStageCompare stage before).ip=
      BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change before.ip+_= _ <;> rw [entry] <;> rfl
  have compareFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageCompareSite stage))
      (getTokenSiteLength (tokenStageCompareSite stage)) before=tokenStageCompare stage before := by
    intro auxiliary
    cases stage <;> rfl
  have branchFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageBranchSite stage))
      (getTokenSiteLength (tokenStageBranchSite stage)) (tokenStageCompare stage before)=tokenStageJump stage before := by
    intro auxiliary
    cases stage <;> rfl
  have firstCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some (tokenStageCompare stage before) := by
    intro auxiliary
    simpa only [compareFixed auxiliary] using get_token_site_step code (tokenStageCompareSite stage) entry auxiliary
  have secondCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (tokenStageCompare stage before)=
      some (tokenStageJump stage before) := by
    intro auxiliary
    simpa only [branchFixed auxiliary] using get_token_site_step compareCode (tokenStageBranchSite stage) compareIp auxiliary
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have active0 : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have compareSp : (tokenStageCompare stage before).regs .sp=before.regs .sp := by
    cases stage <;> rfl
  have active1 : ¬(original.regs .sp).toNat<((tokenStageCompare stage before).regs .sp).toNat := by
    rw [compareSp]
    exact active0
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head firstCert active0 run
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head secondCert active1 firstTail
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (tokenStageJump stage before) world world [] :=
    .cpu active0 ⟨firstAux,firstCert firstAux⟩ firstFrame
      (.cpu active1 ⟨secondAux,secondCert secondAux⟩ secondFrame (.zero _ _))
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      2 before (tokenStageJump stage before) world world [] :=
    .cpu (by rw [entry]; cases stage <;> decide) ⟨firstAux,firstCert firstAux⟩ firstFrame
      (.cpu (by rw [compareIp]; cases stage <;> decide) ⟨secondAux,secondCert secondAux⟩ secondFrame (.zero _ _))
  have full := token_stage_execution stage code entry world
  exact ⟨remaining,by omega,tail,full.2.2.1,full.2.2.2.1,
    actualPrefix,scannerPrefix,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentDecisionStageDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentDecisionStageDraft.admitted_token_parent_decision_stage_two_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenParentDecisionDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenParentDecisionStageDraft

/- SOURCE_ONLY / UNCOMPILED. The actual2/4/6 decision consumes the same
original-parent natural-SP tail, preserving both native prefixes, actual branch
choice, full post and Compatibility. No desired88/118 endpoint is a premise. -/
theorem admitted_token_parent_decision_full_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {original before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=105)
    (upper : (before.regs .sp).toNat+1<32768)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=tokenDecisionCount (readByteReg before .al)+remaining ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        (tokenDecisionState before) out world after events ∧
      RuntimeCodeLoaded (tokenDecisionState before) ∧ TokenDecisionPost before (tokenDecisionState before) ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (tokenDecisionCount (readByteReg before .al)) before (tokenDecisionState before) world world [] ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (tokenDecisionCount (readByteReg before .al)) before (tokenDecisionState before) world world [] ∧
      Compatible (tokenDecisionState before) world := by
  obtain ⟨oneCount,oneEqual,oneTail,oneCode,onePost,onePrefix,oneScanner,oneCompatible⟩ :=
    admitted_token_parent_decision_stage_two_suffix transport .space code entry upper stack initial run
  have full := get_token_decision_execution code entry world
  by_cases space : (readByteReg before .al).toNat≤32
  · refine ⟨oneCount,?_,?_,full.2.2.1,full.2.2.2.1,?_,?_,?_⟩
    · simpa only [tokenDecisionCount,if_pos space] using oneEqual
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneTail
    · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using onePrefix
    · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using oneScanner
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneCompatible
  · have oneIp : (tokenStageJump .space before).ip=109 := by
      simpa [tokenStageTarget,tokenStageTest,space] using onePost.entry
    have oneStack : (tokenStageJump .space before).regs .sp=original.regs .sp-2 :=
      (congrFun onePost.registers .sp).trans stack
    have oneUpper : ((tokenStageJump .space before).regs .sp).toNat+1<32768 := by
      rw [congrFun onePost.registers .sp]
      exact upper
    obtain ⟨twoCount,twoEqual,twoTail,twoCode,twoPost,twoPrefix,twoScanner,twoCompatible⟩ :=
      admitted_token_parent_decision_stage_two_suffix transport .paren oneCode oneIp oneUpper oneStack oneCompatible oneTail
    have oneAl : readByteReg (tokenStageJump .space before) .al=readByteReg before .al := by
      unfold readByteReg
      rw [onePost.registers]
    by_cases paren : (readByteReg before .al).toNat≤41
    · refine ⟨twoCount,?_,?_,full.2.2.1,full.2.2.2.1,?_,?_,?_⟩
      · simp only [tokenDecisionCount,if_neg space,if_pos paren]
        omega
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoTail
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,
          tokenDecisionTwo,tokenDecisionOne,List.nil_append] using onePrefix.append_prefix twoPrefix
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,
          tokenDecisionTwo,tokenDecisionOne,List.nil_append] using oneScanner.append_prefix twoScanner
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoCompatible
    · have twoIp : (tokenStageJump .paren (tokenStageJump .space before)).ip=113 := by
        simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using twoPost.entry
      have twoStack : (tokenStageJump .paren (tokenStageJump .space before)).regs .sp=original.regs .sp-2 :=
        (congrFun twoPost.registers .sp).trans oneStack
      have twoUpper : ((tokenStageJump .paren (tokenStageJump .space before)).regs .sp).toNat+1<32768 := by
        rw [congrFun twoPost.registers .sp]
        exact oneUpper
      obtain ⟨remaining,threeEqual,tail,threeCode,threePost,threePrefix,threeScanner,compatible⟩ :=
        admitted_token_parent_decision_stage_two_suffix transport .lookahead twoCode twoIp twoUpper twoStack twoCompatible twoTail
      refine ⟨remaining,?_,?_,full.2.2.1,full.2.2.2.1,?_,?_,?_⟩
      · simp only [tokenDecisionCount,if_neg space,if_neg paren]
        omega
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using tail
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,
          tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne,List.nil_append] using
          (onePrefix.append_prefix twoPrefix).append_prefix threePrefix
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,
          tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne,List.nil_append] using
          (oneScanner.append_prefix twoScanner).append_prefix threeScanner
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,
          tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using compatible

end SectorLisp.X86.FirmwareAdmittedTokenParentDecisionDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentDecisionDraft.admitted_token_parent_decision_full_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenIterationPostDraft

/- SOURCE_ONLY. This is pure post composition. Constructive consumers supply
all three posts from their actual independently available service/CPU paths. -/
theorem token_iteration_post_of_actual_parts
    {semantic : AssemblyLisp.EvalState} {before middle keyed echoed out : State}
    {world keyboardAfter after : BiosWorld} {key : BiosKey}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (front : TokenLoopPrefixPost semantic before middle scratch token records finish)
    (layout : InterruptLayout middle)
    (keyboard : GetTokenKeyboardPost middle keyed key world keyboardAfter)
    (echo : GetTokenEchoPost semantic keyed echoed scratch
      (appendTokenByte (readByteReg before .dl) token) records finish)
    (queue : after.keys=keyboardAfter.keys)
    (decision : TokenDecisionPost echoed out) (code : RuntimeCodeLoaded out) :
    GetTokenIterationPost semantic before out key world after scratch token records finish := by
  have middleSp : middle.regs .sp=before.regs .sp :=
    front.registers .sp (by decide) (by decide) (by decide)
  have stateCache : getTokenEchoState semantic keyed=keyboardEchoState semantic key := by
    unfold getTokenEchoState keyboardEchoState
    rw [keyboard.result]
  have fullRep : EvalMemoryRep (keyboardEchoState semantic key) echoed := by
    rw [←stateCache]
    exact echo.representation
  have echoedOld : readByteReg echoed .al=readByteReg before .dl := by
    rw [echo.oldCharacter]
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [keyboard.registers .dx (by decide)]
    exact front.pending
  have echoedNew : readByteReg echoed .dl=normalizeEchoByte key.ascii := by
    rw [echo.newCharacter,get_token_keyboard_ascii keyboard]
  have oldCharacter : readByteReg out .al=readByteReg before .dl := by
    unfold readByteReg
    rw [decision.registers]
    exact echoedOld
  have newCharacter : readByteReg out .dl=normalizeEchoByte key.ascii := by
    unfold readByteReg
    rw [decision.registers]
    exact echoedNew
  have preserved : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp →
      out.regs reg=middle.regs reg := by
    intro reg notAx notDx notSp notBp
    exact (congrFun decision.registers reg).trans
      ((echo.registers reg notAx notDx notSp notBp).trans (keyboard.registers reg notAx))
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat →
      offset.toNat+1<32768 → loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have middleAbove : (middle.regs .sp).toNat≤offset.toNat := by rw [middleSp]; exact above
    have keyedAbove : (keyed.regs .sp).toNat≤offset.toNat := by rw [keyboard.stack]; exact middleAbove
    exact (get_token_decision_stack_word decision offset).trans
      ((echo.callerWords offset keyedAbove bound).trans
        ((get_token_keyboard_caller_word layout keyboard middleAbove bound).trans (front.caller offset bound)))
  refine ⟨?_,get_token_decision_eval_memory fullRep decision,
    get_token_decision_prefix echo.prefixRep decision,
    get_token_decision_symbol_scan echo.scanRep decision,code,?_,?_,?_,?_,?_,
    oldCharacter,newCharacter,?_,?_,?_,?_,caller,?_⟩
  · rw [decision.entry,echoedOld,echoedNew]
  · rw [queue]
    exact keyboard.queue
  · exact (congrFun decision.registers .bp).trans (echo.cache.trans keyboard.result)
  · exact (congrFun decision.registers .sp).trans (echo.stack.trans (keyboard.stack.trans middleSp))
  · exact (preserved .di (by decide) (by decide) (by decide) (by decide)).trans front.destination
  · exact (preserved .si (by decide) (by decide) (by decide) (by decide)).trans front.savedCharacter
  · exact decision.segments.trans (echo.segments.trans (keyboard.segments.trans front.segments))
  · exact decision.direction.trans (echo.direction.trans (keyboard.direction.trans front.direction))
  · exact decision.interrupt.trans (echo.interrupt.trans (keyboard.interrupt.trans front.interrupt))
  · exact decision.trap.trans (echo.trap.trans (keyboard.trap.trans front.trap))
  · intro reg notAx notDx notSp notBp notSi notDi
    exact (preserved reg notAx notDx notSp notBp).trans (front.registers reg notAx notSi notDi)

end SectorLisp.X86.FirmwareAdmittedTokenIterationPostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenIterationPostDraft.token_iteration_post_of_actual_parts
namespace SectorLisp.X86.FirmwareAdmittedTokenParentIterationDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedTokenParentPrefixDraft FirmwareAdmittedTokenParentKeyboardDraft
open FirmwareAdmittedTokenParentEchoResourcesDraft FirmwareAdmittedTokenParentDecisionDraft
open FirmwareAdmittedTokenIterationPostDraft

/- SOURCE_ONLY / UNCOMPILED. A complete actual iteration consumes the
original natural-parent trace and retains dual guarded prefixes. Every native
SP guard and service witness is derived from the original ready/saved-stack
resources. No scanner result, independent availability or endpoint is supplied. -/
theorem admitted_token_parent_iteration_actual_full_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State} {world after : BiosWorld}
    {count scratch finish allowance : Nat} {events : List BiosEvent}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ consumed key middle middleWorld remaining tailEvents,
      count=consumed+remaining ∧ 0<consumed ∧
      events=AssemblyReader.keyEvents (tokenReaderContext before) key++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining
        middle out middleWorld after tailEvents ∧
      GetTokenIterationPost semantic before middle key world middleWorld scratch token records finish ∧
      middleWorld.teletype=world.teletype++AssemblyReader.keyRequests (tokenReaderContext before) key ∧
      (∀ point : Address, TokenLowerProtected before point → middle.memory point=before.memory point) ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        consumed before middle world middleWorld (AssemblyReader.keyEvents (tokenReaderContext before) key) ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        consumed before middle world middleWorld (AssemblyReader.keyEvents (tokenReaderContext before) key) ∧
      Compatible middle middleWorld := by
  obtain ⟨auxiliary,frontCount,frontCost,frontTail,frontParent,frontScanner,frontCode,frontPost,frontFrame,frontCompatible⟩ :=
    admitted_token_parent_prefix_four_six_suffix transport ready entry stack initial run
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    frontPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun frontPost.segments .cs).trans ready.cs
  have middleSs := (congrFun frontPost.segments .ss).trans ready.ss
  have layout : InterruptLayout (tokenLoopPrefixState auxiliary before) :=
    ⟨middleSs,by rw [middleSp]; have h:=ready.lower; omega,by rw [middleSp]; exact ready.upper⟩
  have middleSaved : (tokenLoopPrefixState auxiliary before).regs .sp=original.regs .sp-2 :=
    middleSp.trans stack
  obtain ⟨witness,keyCount,keyEvents,keyCost,keyOrder,keyTail,keyPost,keyRep,keyToken,keyScan,keyCode,keyFrame,
      keyParent,keyScanner,keyCompatible⟩ :=
    admitted_token_parent_keyboard_resources_prefixes transport frontPost.represented frontPost.prefix frontPost.symbols
      ready.scratchHigh frontCode frontPost.entry layout middleCs
      (by intro symbol car cdr defined; rw [middleSp];
          have h:=ready.atomicSeparate symbol car cdr defined; omega)
      (by rw [middleSp]; have h:=ready.tableSeparate; omega)
      middleSaved frontCompatible frontTail
  have keySp : (iretData witness.exited).regs .sp=before.regs .sp := keyPost.stack.trans middleSp
  have keySaved : (iretData witness.exited).regs .sp=original.regs .sp-2 := keySp.trans stack
  obtain ⟨echoConsumed,echoed,echoWorld,echoRemaining,tailEvents,echoCost,echoOrder,echoTail,echoPost,
      echoQueue,echoTeletype,echoFrame,echoParent,echoScanner,echoCompatible⟩ :=
    admitted_token_parent_echo_full_lower_suffix transport keyRep keyToken keyScan ready.scratchHigh
      keyCode keyPost.entry ((congrFun keyPost.segments .cs).trans middleCs)
      ((congrFun keyPost.segments .ss).trans middleSs)
      (by rw [keySp]; exact ready.lower) (by rw [keySp]; exact ready.upper)
      (by intro symbol car cdr defined; rw [keySp]; exact ready.atomicSeparate symbol car cdr defined)
      (by rw [keySp]; exact ready.tableSeparate) keySaved keyCompatible keyTail
  have echoedSaved : echoed.regs .sp=original.regs .sp-2 := echoPost.stack.trans keySaved
  have echoedUpper : (echoed.regs .sp).toNat+1<32768 := by
    rw [echoPost.stack,keySp]
    exact ready.upper
  obtain ⟨remaining,decisionCost,tail,lastCode,lastPost,lastPrefix,lastScanner,lastCompatible⟩ :=
    admitted_token_parent_decision_full_suffix transport echoPost.code echoPost.entry
      echoedUpper echoedSaved echoCompatible echoTail
  have fullPost := token_iteration_post_of_actual_parts frontPost layout keyPost echoPost echoQueue lastPost lastCode
  have echoedOld : readByteReg echoed .al=readByteReg before .dl := by
    rw [echoPost.oldCharacter]
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [keyPost.registers .dx (by decide)]
    exact frontPost.pending
  have countSame : tokenDecisionCount (readByteReg echoed .al)=tokenDecisionCount (readByteReg before .dl) :=
    congrArg tokenDecisionCount echoedOld
  have keyedBx : (iretData witness.exited).regs .bx=before.regs .bx :=
    (keyPost.registers .bx (by decide)).trans (frontPost.registers .bx (by decide) (by decide) (by decide))
  let requests := characterRequests
    ⟨readByteReg (iretData witness.exited) .bh,readByteReg (iretData witness.exited) .bl⟩
    (readByteReg (iretData witness.exited) .al)
  have canonicalRequests : requests=AssemblyReader.keyRequests (tokenReaderContext before) witness.key := by
    dsimp only [requests]
    rw [get_token_keyboard_ascii keyPost]
    simp [characterRequests,AssemblyReader.keyRequests,tokenReaderContext,
      readByteReg,byteRegWord,byteRegHigh,keyedBx]
    split <;> rename_i choice <;> simp_all
  have eventOrder : events=AssemblyReader.keyEvents (tokenReaderContext before) witness.key++tailEvents := by
    rw [keyOrder,echoOrder]
    change (.keyboard witness.key::requests.map BiosEvent.teletype++tailEvents)=_
    rw [canonicalRequests]
    simp only [AssemblyReader.keyEvents,List.cons_append]
  have output : echoWorld.teletype=world.teletype++AssemblyReader.keyRequests (tokenReaderContext before) witness.key := by
    change echoWorld.teletype=witness.after.teletype++requests at echoTeletype
    rw [echoTeletype,keyPost.teletype,canonicalRequests]
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (tokenDecisionState echoed).memory point=before.memory point := by
    intro point protection
    have middleProtection : TokenLowerProtected (tokenLoopPrefixState auxiliary before) point := by
      unfold TokenLowerProtected
      rw [middleSp]
      exact protection
    have keyProtection : TokenLowerProtected (iretData witness.exited) point := by
      unfold TokenLowerProtected
      rw [keySp]
      exact protection
    rw [lastPost.memory]
    exact (echoFrame point keyProtection).trans ((keyFrame point middleProtection).trans (frontFrame point protection))
  let consumed := tokenLoopPrefixCount (readByteReg before .dl)+
    (witness.firmwareCount+2+(2+echoConsumed)+tokenDecisionCount (readByteReg before .dl))
  have parentPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      consumed before (tokenDecisionState echoed) world echoWorld
      (AssemblyReader.keyEvents (tokenReaderContext before) witness.key) := by
    have joined := ((frontParent.append_prefix keyParent).append_prefix echoParent).append_prefix lastPrefix
    rw [countSame] at joined
    simpa only [consumed,Nat.add_assoc,List.nil_append,List.append_nil,List.cons_append,
      AssemblyReader.keyEvents,←canonicalRequests] using joined
  have scannerPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      consumed before (tokenDecisionState echoed) world echoWorld
      (AssemblyReader.keyEvents (tokenReaderContext before) witness.key) := by
    have joined := ((frontScanner.append_prefix keyScanner).append_prefix echoScanner).append_prefix lastScanner
    rw [countSame] at joined
    simpa only [consumed,Nat.add_assoc,List.nil_append,List.append_nil,List.cons_append,
      AssemblyReader.keyEvents,←canonicalRequests] using joined
  refine ⟨consumed,witness.key,tokenDecisionState echoed,echoWorld,remaining,tailEvents,
    ?_,?_,eventOrder,tail,fullPost,output,lowFrame,parentPrefix,scannerPrefix,lastCompatible⟩
  · dsimp only [consumed]
    rw [countSame] at decisionCost
    omega
  · dsimp only [consumed]
    unfold tokenLoopPrefixCount
    split <;> omega

end SectorLisp.X86.FirmwareAdmittedTokenParentIterationDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentIterationDraft.admitted_token_parent_iteration_actual_full_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenParentScannerCutDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenParentIterationDraft

/- SOURCE_ONLY / UNCOMPILED. Strong induction on the actual original-parent
count forces progress through native instructions and actual services. The
IP118 child Until is constructed from extracted guarded prefixes; no endpoint
premise, retarget inverse or successful scanner result is supplied. -/
theorem admitted_token_parent_actual_first_ip118_cut
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State} {world after : BiosWorld}
    {count scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish world.keys.length)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ prefixCount remaining middle next prefixEvents tailEvents,
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        prefixCount before middle world next prefixEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before middle world next prefixEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle out next after tailEvents ∧
      Compatible middle next ∧ middle.regs .sp=before.regs .sp := by
  induction count using Nat.strongRecOn generalizing semantic before out world after token events with
  | ind count ih =>
    obtain ⟨consumed,key,middle,middleWorld,remaining,tailEvents,cost,positive,eventOrder,
        tailRun,post,output,lowFrame,parentPrefix,scannerPrefix,middleCompatible⟩ :=
      admitted_token_parent_iteration_actual_full_suffix transport ready entry stack initial run
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · have nextEntry : middle.ip=88 := post.entry.trans keepScanning
      have readyForStep : TokenLoopReady semantic before scratch token records finish
          (middleWorld.keys.length+1) := by
        simpa only [post.queue,List.length_cons] using ready
      have nextReady := get_token_iteration_ready (remaining := middleWorld.keys.length) readyForStep post
      have nextStack : middle.regs .sp=original.regs .sp-2 := post.stack.trans stack
      obtain ⟨prefixCount,lastRemaining,stopped,next,firstEvents,lastEvents,lastCost,lastOrder,
          childUntil,lastParent,lastTail,lastCompatible,lastStack⟩ :=
        ih remaining (by omega) (semantic := keyboardEchoState semantic key) (before := middle)
          (out := out) (world := middleWorld) (after := after)
          (token := appendTokenByte (readByteReg before .dl) token) (events := tailEvents)
          nextReady nextEntry nextStack middleCompatible tailRun
      refine ⟨consumed+prefixCount,lastRemaining,stopped,next,
        AssemblyReader.keyEvents (tokenReaderContext before) key++firstEvents,lastEvents,
        by omega,?_,scannerPrefix.append_until childUntil,parentPrefix.append_prefix lastParent,
        lastTail,lastCompatible,lastStack.trans post.stack⟩
      rw [eventOrder,lastOrder,List.append_assoc]
    · have stopEntry : middle.ip=118 := post.entry.trans (token_decision_stop_target keepScanning)
      have childUntil : AdmittedBiosUntil Protected (fun current => current.ip=118)
          consumed before middle world middleWorld (AssemblyReader.keyEvents (tokenReaderContext before) key) := by
        simpa only [Nat.add_zero,List.append_nil] using
          scannerPrefix.append_until (AdmittedBiosUntil.done stopEntry)
      exact ⟨consumed,remaining,middle,middleWorld,
        AssemblyReader.keyEvents (tokenReaderContext before) key,tailEvents,cost,eventOrder,
        childUntil,parentPrefix,tailRun,middleCompatible,post.stack⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentScannerCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentScannerCutDraft.admitted_token_parent_actual_first_ip118_cut
namespace SectorLisp.X86.FirmwareAdmittedTokenDispatchObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft

/- The actual MOV88/CMP90/JBE92 heads are fixed for every auxiliary. The
branch target remains the native pending-DL choice, with no endpoint oracle. -/
theorem admitted_token_dispatch_three_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=88)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (getTokenLoopSkip before) out world after events ∧
      RuntimeCodeLoaded (getTokenLoopSkip before) ∧
      GetTokenLoopDispatchPost before (getTokenLoopSkip before) ∧
      Compatible (getTokenLoopSkip before) world := by
  have lookIp : (getTokenLoopLook before).ip=90 := by
    change before.ip+2=90
    rw [entry]
    rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by
    change (getTokenLoopLook before).ip+2=92
    rw [lookIp]
    rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail,firstCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport code .look entry
      (by rw [entry]; decide) initial run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .look) 2 before=
      getTokenLoopLook before := rfl
  simp only [getTokenSiteLength] at firstTail firstCompatible
  rw [firstFixed] at firstTail firstCompatible
  obtain ⟨secondAux,secondCount,secondCost,secondFrame,secondTail,secondCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport lookCode .space lookIp
      (by rw [lookIp]; decide) firstCompatible firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .space) 2
      (getTokenLoopLook before)=getTokenLoopSpace before := rfl
  simp only [getTokenSiteLength] at secondTail secondCompatible
  rw [secondFixed] at secondTail secondCompatible
  obtain ⟨thirdAux,remaining,thirdCost,thirdFrame,tail,compatible⟩ :=
    admitted_token_until_cpu_head_compatible transport compareCode .skip compareIp
      (by rw [compareIp]; decide) secondCompatible secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .skip) 2
      (getTokenLoopSpace before)=getTokenLoopSkip before := rfl
  simp only [getTokenSiteLength] at tail compatible
  rw [thirdFixed] at tail compatible
  have full := get_token_loop_dispatch_execution code entry world
  exact ⟨remaining,by omega,tail,full.2.2.1,full.2.2.2.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenDispatchObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenDispatchObservedDraft.admitted_token_dispatch_three_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenPrefixObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft FirmwareAdmittedTokenDispatchObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The actual original token-until118
contains either four or six native CPU edges before INT98. The XOR96 AF is
extracted from that trace. Original full resource and low-RAM posts calibrate
only this already identified state; no availability or loop-success input. -/
theorem admitted_token_ready_prefix_four_six_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ auxiliary remaining, count=tokenLoopPrefixCount (readByteReg before .dl)+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (tokenLoopPrefixState auxiliary before) out world after events ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish ∧
      (∀ point, TokenLowerProtected before point →
        (tokenLoopPrefixState auxiliary before).memory point=before.memory point) ∧
      Compatible (tokenLoopPrefixState auxiliary before) world := by
  obtain ⟨middleCount,countEqual,tail,middleCode,frame,middleCompatible⟩ :=
    admitted_token_dispatch_three_suffix transport ready.code entry initial run
  have represented := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
    (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss
  by_cases space : (readByteReg before .dl).toNat≤32
  · have middleIp : (getTokenLoopSkip before).ip=96 := by
      simpa only [if_pos space] using frame.entry
    obtain ⟨auxiliary,remaining,zeroEqual,zeroFrame,remainingTail,remainingCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport middleCode .zero middleIp
        (by rw [middleIp]; decide) middleCompatible tail
    simp only [getTokenSiteLength] at remainingTail remainingCompatible
    change AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
      (getTokenLoopKeyboard auxiliary before) out world after events at remainingTail
    change Compatible (getTokenLoopKeyboard auxiliary before) world at remainingCompatible
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2,?_,?_⟩
    · simp only [tokenLoopPrefixCount,if_pos space]
      omega
    · simpa only [tokenLoopPrefixState,if_pos space] using remainingTail
    · intro point protection
      exact get_token_loop_lower_frame ready entry auxiliary world protection
    · simpa only [tokenLoopPrefixState,if_pos space] using remainingCompatible
  · have middleIp : (getTokenLoopSkip before).ip=94 := by
      simpa only [if_neg space] using frame.entry
    have middleCs : (getTokenLoopSkip before).segments .cs=0x7c0 :=
      (congrFun frame.segments .cs).trans ready.cs
    have middleEs : (getTokenLoopSkip before).segments .es=0x7c0 :=
      (congrFun frame.segments .es).trans ready.es
    have middleHigh : 32768+4*semantic.data.next≤((getTokenLoopSkip before).regs .di).toNat := by
      rw [frame.registers .di (by decide)]
      exact ready.heapSeparate
    have store := get_token_store_execution middleCode middleIp (frame.direction.trans ready.forward) world
    have storePost := store.2.2.1
    have storeCode := get_token_store_code middleCode middleCs middleEs (by omega)
    obtain ⟨storeAux,storeCount,storeEqual,storeFrame,storeTail,storeCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport middleCode .store middleIp
        (by rw [middleIp]; decide) middleCompatible tail
    have storeFixed : RuntimeCore.execute storeAux (getTokenSiteInstruction .store) 1 (getTokenLoopSkip before)=
        getTokenStore (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at storeTail storeCompatible
    rw [storeFixed] at storeTail storeCompatible
    obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeFrame,exchangeTail,exchangeCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport storeCode .exchange storePost.entry
        (by rw [storePost.entry]; decide) storeCompatible storeTail
    have exchangeFixed : RuntimeCore.execute exchangeAux (getTokenSiteInstruction .exchange) 1
        (getTokenStore (getTokenLoopSkip before))=getTokenExchange (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at exchangeTail exchangeCompatible
    rw [exchangeFixed] at exchangeTail exchangeCompatible
    have exchangeCode : RuntimeCodeLoaded (getTokenExchange (getTokenLoopSkip before)) := storeCode
    have exchangeIp : (getTokenExchange (getTokenLoopSkip before)).ip=96 := by
      change (getTokenStore (getTokenLoopSkip before)).ip+1=96
      rw [storePost.entry]
      rfl
    obtain ⟨auxiliary,remaining,zeroEqual,zeroFrame,remainingTail,remainingCompatible⟩ :=
      admitted_token_until_cpu_head_compatible transport exchangeCode .zero exchangeIp
        (by rw [exchangeIp]; decide) exchangeCompatible exchangeTail
    simp only [getTokenSiteLength] at remainingTail remainingCompatible
    change AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
      (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) out world after events at remainingTail
    change Compatible (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) world at remainingCompatible
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2,?_,?_⟩
    · simp only [tokenLoopPrefixCount,if_neg space]
      omega
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingTail
    · intro point protection
      exact get_token_loop_lower_frame ready entry auxiliary world protection
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingCompatible

end SectorLisp.X86.FirmwareAdmittedTokenPrefixObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenPrefixObservedDraft.admitted_token_ready_prefix_four_six_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenKeyboardObservedResourcesDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedIoObservedHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual98 SAME service head supplies
its independent first-IRET witness and untouched suffix. No firmware
availability, raw preservation environment or completed iteration is an input. -/
theorem admitted_token_keyboard_observed_resources
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {halt : State → Prop}
    {before out : State} {world after : BiosWorld} {count scratch finish : Nat}
    {events : List BiosEvent} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-6)
    (tableSeparate : finish<(before.regs .sp).toNat-6)
    (active : ¬halt before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ (witness : AdmittedKeyboardFirmwareWitness Protected before world), ∃ remaining tailEvents,
      count=witness.firmwareCount+2+remaining ∧
      events=.keyboard witness.key::tailEvents ∧
      AdmittedBiosUntil Protected halt remaining (iretData witness.exited)
        out witness.after after tailEvents ∧
      GetTokenKeyboardPost before (iretData witness.exited) witness.key world witness.after ∧
      EvalMemoryRep semantic (iretData witness.exited) ∧
      TokenPrefixRep (iretData witness.exited) scratch token ∧
      SymbolScanRep (iretData witness.exited) 0 records finish ∧
      RuntimeCodeLoaded (iretData witness.exited) ∧
      (∀ point : Address, TokenLowerProtected before point →
        (iretData witness.exited).memory point=before.memory point) ∧
      Compatible (iretData witness.exited) witness.after := by
  obtain ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩ :=
    admitted_keyboard_until_actual_witness (Protected := Protected)
      transport code entry active initial run
  have represented := get_token_keyboard_eval_memory rep layout post fields
  have tokenRep := get_token_keyboard_prefix prefixRep layout post rep.heap.ds high
  have symbols := get_token_keyboard_symbol_scan scan layout post rep.heap.ds tableSeparate
  have loaded := get_token_keyboard_code layout post code cs
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (iretData witness.exited).memory point=before.memory point := by
    intro point protection
    exact get_token_keyboard_lower_frame post protection
  exact ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,
    represented,tokenRep,symbols,loaded,lowFrame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenKeyboardObservedResourcesDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenKeyboardObservedResourcesDraft.admitted_token_keyboard_observed_resources
namespace SectorLisp.X86.FirmwareAdmittedCharacterTokenTailObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Actual153 CMP/155 JE/157 XCHG/158
RET consume the SAME parent token-until118, leaving its original suffix.
No child-SP halt, completed character trace or chosen return address is input. -/
private theorem fixed_head
    {Protected : Address → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PutCharSite)
    (entry : before.ip=BitVec.ofNat 16 (putCharSiteOffset site))
    (fixed : ∀ auxiliary, RuntimeCore.execute auxiliary (putCharSiteInstruction site)
      (putCharSiteLength site) before=RuntimeCore.execute false (putCharSiteInstruction site)
      (putCharSiteLength site) before)
    (active : ¬before.ip=118)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      OutsideInterpreterWriteFrame before (RuntimeCore.execute false
        (putCharSiteInstruction site) (putCharSiteLength site) before) ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) before)
        out world after events := by
  have decoded := put_char_trace_decode code site entry
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ := admitted_until_cpu_choices_head
    (next := fun _ => RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) before)
    (fun auxiliary => by
      simpa [RuntimeCore.stepWithAuxiliary,decoded] using congrArg some (fixed auxiliary)) active run
  exact ⟨remaining,cost,frame,tail⟩

theorem admitted_character_noncr_four_token_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=153)
    (notCr : readByteReg before .al≠BitVec.ofNat 8 13) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (putCharReturn before) out world after events ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        4 before (putCharReturn before) world world [] ∧
      PutCharReturnPost before (putCharReturn before) ∧
      RuntimeCodeLoaded (putCharReturn before) ∧ Compatible (putCharReturn before) world := by
  have dispatch := put_char_dispatch_execution code entry world
  have compareCode : RuntimeCodeLoaded (putCharCompare before) := code
  have compareIp : (putCharCompare before).ip=155 := by
    change before.ip+2=155
    rw [entry]
    rfl
  have exchangeIp : (putCharDispatch before).ip=157 := by
    simpa only [if_neg notCr] using dispatch.2.2.2.1.entry
  have exchangeCode := dispatch.2.2.1
  have retIp : (putCharExchange before).ip=158 := by
    change (putCharDispatch before).ip+1=158
    rw [exchangeIp]
    rfl
  have retCode : RuntimeCodeLoaded (putCharExchange before) := exchangeCode
  have a0 : ¬before.ip=118 := by rw [entry]; decide
  have a1 : ¬(putCharCompare before).ip=118 := by rw [compareIp]; decide
  have a2 : ¬(putCharDispatch before).ip=118 := by rw [exchangeIp]; decide
  have a3 : ¬(putCharExchange before).ip=118 := by rw [retIp]; decide
  obtain ⟨c1,e1,f1,t1⟩ := fixed_head code .compare entry (fun _ => rfl) a0 run
  change OutsideInterpreterWriteFrame before (putCharCompare before) at f1
  change AdmittedBiosUntil Protected (fun current => current.ip=118) c1 (putCharCompare before) out world after events at t1
  obtain ⟨c2,e2,f2,t2⟩ := fixed_head compareCode .branch compareIp (fun _ => rfl) a1 t1
  change OutsideInterpreterWriteFrame (putCharCompare before) (putCharDispatch before) at f2
  change AdmittedBiosUntil Protected (fun current => current.ip=118) c2 (putCharDispatch before) out world after events at t2
  obtain ⟨c3,e3,f3,t3⟩ := fixed_head exchangeCode .exchange exchangeIp (fun _ => rfl) a2 t2
  change OutsideInterpreterWriteFrame (putCharDispatch before) (putCharExchange before) at f3
  change AdmittedBiosUntil Protected (fun current => current.ip=118) c3 (putCharExchange before) out world after events at t3
  obtain ⟨remaining,e4,f4,tail⟩ := fixed_head retCode .returned retIp (fun _ => rfl) a3 t3
  change OutsideInterpreterWriteFrame (putCharExchange before) (putCharReturn before) at f4
  change AdmittedBiosUntil Protected (fun current => current.ip=118) remaining (putCharReturn before) out world after events at tail
  have stepAt : ∀ (st : State) (loaded : RuntimeCodeLoaded st) (site : PutCharSite)
      (ip : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)),
      RuntimeCore.Step st (RuntimeCore.execute false (putCharSiteInstruction site) (putCharSiteLength site) st) := by
    intro st loaded site ip
    exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode loaded site ip]⟩
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      4 before (putCharReturn before) world world [] :=
    .cpu a0 (stepAt before code .compare entry) f1
      (.cpu a1 (stepAt _ compareCode .branch compareIp) f2
        (.cpu a2 (stepAt _ exchangeCode .exchange exchangeIp) f3
          (.cpu a3 (stepAt _ retCode .returned retIp) f4 (.zero _ _))))
  have full := put_char_return_execution code entry notCr world
  exact ⟨remaining,by omega,tail,actualPrefix,full.2.2.2.1,full.2.2.1,
    actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedCharacterTokenTailObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterTokenTailObservedDraft.admitted_character_noncr_four_token_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterTokenNonCrObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedIoObservedHeadDraft
open FirmwareAdmittedServiceWitnessDraft FirmwareAdmittedCharacterTokenTailObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Preserve the original token IP118
halt throughout149 MOV, actual151 service and153 four-CPU tail. A full
character post is derived at the actual return; no child endpoint/count,
availability or raw firmware environment is supplied. -/
theorem admitted_character_noncr_token_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (notCr : readByteReg before .al≠BitVec.ofNat 8 13) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ (witness : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world), ∃
      remaining tailEvents,
      count=witness.firmwareCount+7+remaining ∧
      events=.teletype witness.request::tailEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (putCharReturn (iretData witness.exited)) out witness.after after tailEvents ∧
      PrintCharacterPost context before (putCharReturn (iretData witness.exited)) world witness.after ∧
      witness.request=⟨readByteReg before .al,context.page,context.color⟩ ∧
      Compatible (putCharReturn (iretData witness.exited)) witness.after := by
  have decoded := put_char_trace_decode code .request entry
  have active : ¬before.ip=118 := by rw [entry]; decide
  obtain ⟨auxiliary,requestCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head
      (next := fun _ => putCharRequestState before)
      (fun auxiliary => by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl) active run
  change OutsideInterpreterWriteFrame before (putCharRequestState before) at firstFrame
  change AdmittedBiosUntil Protected (fun current => current.ip=118)
    requestCount (putCharRequestState before) out world after events at firstTail
  have firstStep : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl⟩
  have requestCompatible := transport.cpu initial firstStep firstFrame
  obtain ⟨cpu,bios,requestIp,requestCode,exactCPU⟩ := put_char_entry_execution code entry world
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  have requestActive : ¬(putCharRequestState before).ip=118 := by rw [requestIp]; decide
  obtain ⟨witness,tailCount,tailEvents,serviceCost,eventOrder,serviceTail,biosPost,serviceCompatible⟩ :=
    admitted_teletype_until_actual_witness (Protected := Protected)
      transport requestCode requestIp requestActive requestCompatible firstTail
  have serviceCode := put_char_bios_code requestLayout biosPost requestCode
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceNotCr : readByteReg (iretData witness.exited) .al≠BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact notCr
  obtain ⟨remaining,tailCost,tail,actualTail,returnPost,returnCode,compatible⟩ :=
    admitted_character_noncr_four_token_parent_suffix transport serviceCode biosPost.entry
      serviceNotCr serviceCompatible serviceTail
  let rawWitness := witness.toRawWitness
  have original := put_char_single_execution code entry cs requestLayout notCr
    rawWitness.valid rawWitness.firmware rawWitness.returned rawWitness.service rawWitness.abi
  have post := print_character_single_post rep notCr original.2.2
  have requestSame : witness.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    have request := biosPost.request.trans moved.2.1
    simpa only [teletypeRequest,rep.page,rep.color] using request
  exact ⟨witness,remaining,tailEvents,by omega,eventOrder,tail,(by simpa only [rawWitness,AdmittedTeletypeFirmwareWitness.toRawWitness] using post),requestSame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCharacterTokenNonCrObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterTokenNonCrObservedDraft.admitted_character_noncr_token_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterTokenCrPrefixObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Current CPUChoices81 preserves the
actual same trace/frames and extracts the XOR AF. Real site certificates fix
CMP/JE successors without assuming a caller return or firmware completion. -/

theorem admitted_cr_three_token_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {st out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count st out world after events) :
    ∃ auxiliary remaining,
      count=3+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        remaining (putLfState auxiliary (putCharDispatch st)) out world after events ∧
      Compatible (putLfState auxiliary (putCharDispatch st)) world ∧
      RuntimeCodeLoaded (putLfState auxiliary (putCharDispatch st)) ∧
      (putLfState auxiliary (putCharDispatch st)).ip=149 ∧
      readByteReg (putLfState auxiliary (putCharDispatch st)) .al=BitVec.ofNat 8 10 ∧
      (putLfState auxiliary (putCharDispatch st)).regs .sp=st.regs .sp := by
  have compareCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (putCharCompare st) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode code .compare entry]
    rfl
  obtain ⟨compareAux,compareCount,compareCost,compareFrame,compareTail⟩ :=
    admitted_until_cpu_choices_head compareCert (by rw [entry]; decide) run
  have compareCompatible := transport.cpu initial ⟨compareAux,compareCert compareAux⟩ compareFrame
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareIp : (putCharCompare st).ip=155 := by
    change st.ip+2=155
    rw [entry]
    rfl
  have compareSp : (putCharCompare st).regs .sp=st.regs .sp := rfl
  have branchCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (putCharCompare st)=
      some (putCharDispatch st) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode compareCode .branch compareIp]
    rfl
  obtain ⟨branchAux,branchCount,branchCost,branchFrame,branchTail⟩ :=
    admitted_until_cpu_choices_head branchCert
      (by rw [compareIp]; decide) compareTail
  have dispatchCompatible := transport.cpu compareCompatible ⟨branchAux,branchCert branchAux⟩ branchFrame
  have dispatch := put_char_dispatch_execution code entry world
  have dispatchFrame := dispatch.2.2.2.1
  have dispatchSp : (putCharDispatch st).regs .sp=st.regs .sp := congrFun dispatchFrame.registers .sp
  have lfIp : (putCharDispatch st).ip=147 := by simpa only [if_pos cr] using dispatchFrame.entry
  have lfCr : readByteReg (putCharDispatch st) .al=BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [dispatchFrame.registers]
    exact cr
  have xorCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (putCharDispatch st)=
      some (putLfState auxiliary (putCharDispatch st)) := by
    intro auxiliary
    simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode dispatch.2.2.1 .lf lfIp]
    rfl
  obtain ⟨auxiliary,remaining,xorCost,xorFrame,tail⟩ :=
    admitted_until_cpu_choices_head xorCert
      (by rw [lfIp]; decide) branchTail
  have compatible := transport.cpu dispatchCompatible ⟨auxiliary,xorCert auxiliary⟩ xorFrame
  have lf := (put_lf_execution dispatch.2.2.1 lfIp world).1 auxiliary
  have lfFrame := put_lf_frame (putCharDispatch st) auxiliary
  exact ⟨auxiliary,remaining,by omega,tail,compatible,lf.2.2.2,lf.2.2.1,
    (put_lf_character auxiliary lfCr).1,
    (lfFrame.2.2.1 .sp (by decide)).trans dispatchSp⟩

end SectorLisp.X86.FirmwareAdmittedCharacterTokenCrPrefixObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterTokenCrPrefixObservedDraft.admitted_cr_three_token_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterTokenCrObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedIoObservedHeadDraft FirmwareAdmittedServiceWitnessDraft
open FirmwareAdmittedCharacterTokenCrPrefixObservedDraft FirmwareAdmittedCharacterTokenNonCrObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both actual151 services and XOR147
are extracted from the SAME original token-until118. No availability, child
SP halt, completed echo or desired caller endpoint/count is an input. -/
theorem admitted_character_cr_token_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (cr : readByteReg before .al=BitVec.ofNat 8 13) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ (first : AdmittedTeletypeFirmwareWitness Protected (putCharRequestState before) world)
      (auxiliary : Bool)
      (second : AdmittedTeletypeFirmwareWitness Protected
        (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after), ∃
      remaining lastEvents,
      count=first.firmwareCount+second.firmwareCount+13+remaining ∧
      events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)++lastEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (putCharReturn (iretData second.exited)) out second.after after lastEvents ∧
      PrintCharacterPost context before (putCharReturn (iretData second.exited)) world second.after ∧
      Compatible (putCharReturn (iretData second.exited)) second.after := by
  have decoded := put_char_trace_decode code .request entry
  have active : ¬before.ip=118 := by rw [entry]; decide
  obtain ⟨auxiliary,requestCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head
      (next := fun _ => putCharRequestState before)
      (fun auxiliary => by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl) active run
  change OutsideInterpreterWriteFrame before (putCharRequestState before) at firstFrame
  change AdmittedBiosUntil Protected (fun current => current.ip=118)
    requestCount (putCharRequestState before) out world after events at firstTail
  have firstStep : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]; rfl⟩
  have requestCompatible := transport.cpu initial firstStep firstFrame
  obtain ⟨cpu,bios,requestIp,requestCode,exactCPU⟩ := put_char_entry_execution code entry world
  have moved := put_char_request_frame before
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp :=
    moved.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  have requestActive : ¬(putCharRequestState before).ip=118 := by rw [requestIp]; decide
  obtain ⟨first,tailCount,tailEvents,serviceCost,eventOrder,serviceTail,biosPost,serviceCompatible⟩ :=
    admitted_teletype_until_actual_witness (Protected := Protected)
      transport requestCode requestIp requestActive requestCompatible firstTail
  have serviceCode := put_char_bios_code requestLayout biosPost requestCode
    ((congrFun moved.2.2.2.1 .cs).trans cs)
  have serviceCr : readByteReg (iretData first.exited) .al=BitVec.ofNat 8 13 := by
    rw [put_char_trace_character biosPost]
    exact cr
  obtain ⟨auxiliary,lfCount,dispatchCost,lfTail,lfCompatible,lfCode,lfIp,lfCharacter,lfSp⟩ :=
    admitted_cr_three_token_parent_suffix transport serviceCode biosPost.entry serviceCr
      serviceCompatible serviceTail
  let rawFirst := first.toRawWitness
  have originalPrefix := put_char_cr_prefix_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
  have prefixPost : PutCharCrPrefixPost before (putCharLfStart auxiliary first.exited)
      first.request world first.after := originalPrefix.2.2
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun prefixPost.segments .ss).trans layout.ss,
      by rw [prefixPost.stack]; exact layout.lower,
      by rw [prefixPost.stack]; exact layout.upper⟩
  have lfCs : (putCharLfStart auxiliary first.exited).segments .cs=0x7c0 := by
    rw [prefixPost.segments]
    exact cs
  have bx : (putCharLfStart auxiliary first.exited).regs .bx=before.regs .bx :=
    prefixPost.registers .bx (by decide)
  have lfRep : PrintContextRep context (putCharLfStart auxiliary first.exited) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color
  have lfNotCr : readByteReg (putCharLfStart auxiliary first.exited) .al≠BitVec.ofNat 8 13 := by
    rw [prefixPost.character]
    decide
  obtain ⟨second,remaining,lastEvents,secondCost,secondEvents,tail,secondPost,secondRequest,compatible⟩ :=
    admitted_character_noncr_token_parent_suffix (Protected := Protected)
      transport lfCode lfIp lfLayout lfCs lfRep lfNotCr lfCompatible lfTail
  have firstRequest : first.request=⟨readByteReg before .al,context.page,context.color⟩ := by
    simpa only [teletypeRequest,rep.page,rep.color] using prefixPost.request
  have canonicalEvents : events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)++lastEvents := by
    rw [secondEvents,firstRequest,secondRequest] at eventOrder
    simpa only [lfCharacter,characterRequests,if_pos cr,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using eventOrder
  let rawSecond := second.toRawWitness
  have original := put_char_cr_execution code entry cs requestLayout cr
    rawFirst.valid rawFirst.firmware rawFirst.returned rawFirst.service rawFirst.abi auxiliary
    rawSecond.valid rawSecond.firmware rawSecond.returned rawSecond.service rawSecond.abi
  have post := print_character_cr_post rep cr prefixPost.character original.2.2
  exact ⟨first,auxiliary,second,remaining,lastEvents,by omega,canonicalEvents,tail,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCharacterTokenCrObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterTokenCrObservedDraft.admitted_character_cr_token_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedCharacterTokenObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCharacterTokenNonCrObservedDraft FirmwareAdmittedCharacterTokenCrObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Both original149 paths share the
original token-until118 halt. Actual firmware and CPU segments determine
consumed cost, returned state and intermediate world; none is an input. -/
theorem admitted_character_token_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ consumed returned middleWorld remaining tailEvents,
      count=consumed+remaining ∧
      events=((characterRequests context (readByteReg before .al)).map BiosEvent.teletype)++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        returned out middleWorld after tailEvents ∧
      PrintCharacterPost context before returned world middleWorld ∧ Compatible returned middleWorld := by
  by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,remaining,tailEvents,cost,eventOrder,tail,post,compatible⟩ :=
      admitted_character_cr_token_parent_suffix (Protected := Protected)
        transport code entry layout cs rep cr initial run
    exact ⟨first.firmwareCount+second.firmwareCount+13,_,second.after,remaining,tailEvents,
      cost,eventOrder,tail,post,compatible⟩
  · obtain ⟨witness,remaining,tailEvents,cost,eventOrder,tail,post,request,compatible⟩ :=
      admitted_character_noncr_token_parent_suffix (Protected := Protected)
        transport code entry layout cs rep cr initial run
    refine ⟨witness.firmwareCount+7,_,witness.after,remaining,tailEvents,cost,?_,tail,post,compatible⟩
    simpa only [characterRequests,if_neg cr,List.map_cons,List.map_nil,request,
      List.cons_append,List.nil_append] using eventOrder

end SectorLisp.X86.FirmwareAdmittedCharacterTokenObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCharacterTokenObservedDraft.admitted_character_token_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenEchoObservedEntryDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Consume two actual CPU edges of
one SAME token-until118 run. Pure prelude calibrates resources only after
the actual successor/suffix/frame have been extracted. -/
theorem admitted_token_echo_two_observed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (getTokenEchoCall before) out world after events ∧
      MachineHeap (getTokenEchoCall before) heap next ∧
      RuntimeCodeLoaded (getTokenEchoCall before) ∧
      (getTokenEchoCall before).ip=149 ∧
      loadWord (getTokenEchoCall before) .ss ((getTokenEchoCall before).regs .sp)=105 ∧
      OutsideInterpreterWriteFrame before (getTokenCache before) ∧
      OutsideInterpreterWriteFrame (getTokenCache before) (getTokenEchoCall before) ∧
      Compatible (getTokenEchoCall before) world := by
  have active : ¬before.ip=118 := by rw [entry]; decide
  obtain ⟨cacheAux,cacheCount,cacheCost,cacheFrame,cacheTail⟩ :=
    admitted_until_cpu_choices_head (fun auxiliary => get_token_site_step code .cache entry auxiliary) active run
  have cacheFixed : RuntimeCore.execute cacheAux (getTokenSiteInstruction .cache)
      (getTokenSiteLength .cache) before=getTokenCache before := rfl
  rw [cacheFixed] at cacheFrame cacheTail
  have cacheCode : RuntimeCodeLoaded (getTokenCache before) := code
  have cacheIp : (getTokenCache before).ip=102 := by
    change before.ip+2=102
    rw [entry]
    rfl
  have cacheActive : ¬(getTokenCache before).ip=118 := by rw [cacheIp]; decide
  obtain ⟨callAux,remaining,callCost,callFrame,tail⟩ :=
    admitted_until_cpu_choices_head
      (fun auxiliary => get_token_site_step cacheCode .echo cacheIp auxiliary) cacheActive cacheTail
  have callFixed : RuntimeCore.execute callAux (getTokenSiteInstruction .echo)
      (getTokenSiteLength .echo) (getTokenCache before)=getTokenEchoCall before := rfl
  rw [callFixed] at callFrame tail
  have cacheStep : RuntimeCore.Step before (getTokenCache before) := by
    exact ⟨cacheAux,by simpa only [cacheFixed] using get_token_site_step code .cache entry cacheAux⟩
  have callStep : RuntimeCore.Step (getTokenCache before) (getTokenEchoCall before) := by
    exact ⟨callAux,by simpa only [callFixed] using get_token_site_step cacheCode .echo cacheIp callAux⟩
  have cacheCompatible := transport.cpu initial cacheStep cacheFrame
  have compatible := transport.cpu cacheCompatible callStep callFrame
  have full := get_token_echo_prelude_execution rep code entry cs ss lower upper world
  exact ⟨remaining,by omega,tail,full.2.2.1,full.2.2.2.1,
    full.2.2.2.2.1,get_token_echo_return_word entry,cacheFrame,callFrame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenEchoObservedEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoObservedEntryDraft.admitted_token_echo_two_observed_entry
namespace SectorLisp.X86.FirmwareAdmittedTokenEchoObservedResourcesDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenEchoObservedEntryDraft FirmwareAdmittedCharacterTokenObservedDraft
open FirmwareAdmittedTokenEchoPostDraft FirmwareAdmittedTokenEchoLowerPostDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real100 MOV/102 CALL followed by
both actual149 character paths preserve the SAME original IP118 suffix.
Full echo105 post and every original low byte are outputs, never premises. -/
theorem admitted_token_echo_actual_full_lower_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before out : State} {world after : BiosWorld}
    {count scratch finish : Nat} {events : List BiosEvent}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=100)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ consumed returned middleWorld remaining tailEvents,
      count=(2+consumed)+remaining ∧
      events=((characterRequests ⟨readByteReg before .bh,readByteReg before .bl⟩
        (readByteReg before .al)).map BiosEvent.teletype)++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        returned out middleWorld after tailEvents ∧
      GetTokenEchoPost semantic before returned scratch token records finish ∧
      middleWorld.keys=world.keys ∧
      middleWorld.teletype=world.teletype++characterRequests
        ⟨readByteReg before .bh,readByteReg before .bl⟩ (readByteReg before .al) ∧
      (∀ point : Address, TokenLowerProtected before point → returned.memory point=before.memory point) ∧
      Compatible returned middleWorld := by
  obtain ⟨childCount,firstCost,childTail,calledHeap,calledCode,calledIp,saved,cacheFrame,callFrame,calledCompatible⟩ :=
    admitted_token_echo_two_observed_entry transport rep.heap code entry cs ss (by omega) upper initial run
  have registers := get_token_echo_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledLayout : InterruptLayout (getTokenEchoCall before) :=
    ⟨(congrFun registers.2.2.2.1 .ss).trans ss,
      by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledCs := (congrFun registers.2.2.2.1 .cs).trans cs
  let context : PrintContext := ⟨readByteReg before .bh,readByteReg before .bl⟩
  have calledBx : (getTokenEchoCall before).regs .bx=before.regs .bx :=
    registers.2.2.1 .bx (by decide) (by decide)
  have contextRep : PrintContextRep context (getTokenEchoCall before) := by
    constructor <;> simp only [context,readByteReg,byteRegWord,byteRegHigh,calledBx]
  obtain ⟨consumed,returned,middleWorld,remaining,tailEvents,childCost,eventOrder,tail,characterPost,compatible⟩ :=
    admitted_character_token_parent_suffix (Protected := Protected)
      transport calledCode calledIp calledLayout calledCs contextRep calledCompatible childTail
  have fullPost := token_echo_full_post_of_actual_character rep prefixRep scan high code entry cs ss lower upper
    fields tableSeparate characterPost
  have calledAl : readByteReg (getTokenEchoCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false]
    rw [registers.2.2.1 .ax (by decide) (by decide)]
  have output := characterPost.teletype
  rw [calledAl] at eventOrder output
  have lowFrame : ∀ point : Address, TokenLowerProtected before point → returned.memory point=before.memory point := by
    intro point protection
    exact token_echo_lower_frame_of_actual_character_post entry ss lower upper characterPost protection
  exact ⟨consumed,returned,middleWorld,remaining,tailEvents,by omega,
    by simpa only [context] using eventOrder,tail,fullPost,characterPost.queue,
    by simpa only [context] using output,lowFrame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenEchoObservedResourcesDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEchoObservedResourcesDraft.admitted_token_echo_actual_full_lower_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenDecisionStageObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Each native CMP/Jcc pair consumes
two CPU edges of the SAME token-until118. The third comparison occupies
three bytes but remains one edge. No desired branch flag/endpoint is input. -/
theorem admitted_token_decision_stage_two_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (stage : TokenDecisionStage) (code : RuntimeCodeLoaded before)
    (entry : before.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage)))
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (tokenStageJump stage before) out world after events ∧
      RuntimeCodeLoaded (tokenStageJump stage before) ∧
      TokenDecisionStagePost stage before (tokenStageJump stage before) ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        2 before (tokenStageJump stage before) world world [] ∧
      Compatible (tokenStageJump stage before) world := by
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage before) := by
    cases stage <;> exact code
  have compareIp : (tokenStageCompare stage before).ip=
      BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change before.ip+_= _ <;> rw [entry] <;> rfl
  have compareFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageCompareSite stage))
      (getTokenSiteLength (tokenStageCompareSite stage)) before=tokenStageCompare stage before := by
    intro auxiliary
    cases stage <;> rfl
  have branchFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageBranchSite stage))
      (getTokenSiteLength (tokenStageBranchSite stage)) (tokenStageCompare stage before)=tokenStageJump stage before := by
    intro auxiliary
    cases stage <;> rfl
  have firstCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some (tokenStageCompare stage before) := by
    intro auxiliary
    simpa only [compareFixed auxiliary] using get_token_site_step code (tokenStageCompareSite stage) entry auxiliary
  have secondCert : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (tokenStageCompare stage before)=
      some (tokenStageJump stage before) := by
    intro auxiliary
    simpa only [branchFixed auxiliary] using get_token_site_step compareCode (tokenStageBranchSite stage) compareIp auxiliary
  have active0 : ¬before.ip=118 := by
    rw [entry]
    cases stage <;> decide
  have active1 : ¬(tokenStageCompare stage before).ip=118 := by
    rw [compareIp]
    cases stage <;> decide
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head firstCert active0 run
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head secondCert active1 firstTail
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => current.ip=118)
      2 before (tokenStageJump stage before) world world [] :=
    .cpu active0 ⟨firstAux,firstCert firstAux⟩ firstFrame
      (.cpu active1 ⟨secondAux,secondCert secondAux⟩ secondFrame (.zero _ _))
  have full := token_stage_execution stage code entry world
  exact ⟨remaining,by omega,tail,full.2.2.1,full.2.2.2.1,
    actualPrefix,actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedTokenDecisionStageObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenDecisionStageObservedDraft.admitted_token_decision_stage_two_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenDecisionObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenDecisionStageObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original AL selects the actual
2/4/6-edge decision; original DL selects the last jump. Every consumed edge
retains the SAME token-IP118 suffix, worlds/events and actual outside frame. -/
theorem admitted_token_decision_full_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=105) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ remaining, count=tokenDecisionCount (readByteReg before .al)+remaining ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        (tokenDecisionState before) out world after events ∧
      RuntimeCodeLoaded (tokenDecisionState before) ∧ TokenDecisionPost before (tokenDecisionState before) ∧
      AdmittedBiosPrefix Protected (fun current => current.ip=118)
        (tokenDecisionCount (readByteReg before .al)) before (tokenDecisionState before) world world [] ∧
      Compatible (tokenDecisionState before) world := by
  obtain ⟨oneCount,oneEqual,oneTail,oneCode,onePost,onePrefix,oneCompatible⟩ :=
    admitted_token_decision_stage_two_suffix transport .space code entry initial run
  have full := get_token_decision_execution code entry world
  by_cases space : (readByteReg before .al).toNat≤32
  · refine ⟨oneCount,?_,?_,full.2.2.1,full.2.2.2.1,?_,?_⟩
    · simpa only [tokenDecisionCount,if_pos space] using oneEqual
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneTail
    · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using onePrefix
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneCompatible
  · have oneIp : (tokenStageJump .space before).ip=109 := by
      simpa [tokenStageTarget,tokenStageTest,space] using onePost.entry
    obtain ⟨twoCount,twoEqual,twoTail,twoCode,twoPost,twoPrefix,twoCompatible⟩ :=
      admitted_token_decision_stage_two_suffix transport .paren oneCode oneIp oneCompatible oneTail
    have oneAl : readByteReg (tokenStageJump .space before) .al=readByteReg before .al := by
      unfold readByteReg
      rw [onePost.registers]
    by_cases paren : (readByteReg before .al).toNat≤41
    · refine ⟨twoCount,?_,?_,full.2.2.1,full.2.2.2.1,?_,?_⟩
      · simp only [tokenDecisionCount,if_neg space,if_pos paren]
        omega
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoTail
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,
          tokenDecisionTwo,tokenDecisionOne,List.nil_append] using onePrefix.append_prefix twoPrefix
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoCompatible
    · have twoIp : (tokenStageJump .paren (tokenStageJump .space before)).ip=113 := by
        simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using twoPost.entry
      obtain ⟨remaining,threeEqual,tail,threeCode,threePost,threePrefix,compatible⟩ :=
        admitted_token_decision_stage_two_suffix transport .lookahead twoCode twoIp twoCompatible twoTail
      refine ⟨remaining,?_,?_,full.2.2.1,full.2.2.2.1,?_,?_⟩
      · simp only [tokenDecisionCount,if_neg space,if_neg paren]
        omega
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using tail
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,
          tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne,List.nil_append] using
          (onePrefix.append_prefix twoPrefix).append_prefix threePrefix
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,
          tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using compatible

end SectorLisp.X86.FirmwareAdmittedTokenDecisionObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenDecisionObservedDraft.admitted_token_decision_full_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenIterationObservedDraft

open AssemblyPrinter ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenPrefixObservedDraft FirmwareAdmittedTokenKeyboardObservedResourcesDraft
open FirmwareAdmittedTokenEchoObservedResourcesDraft FirmwareAdmittedTokenDecisionObservedDraft
open FirmwareAdmittedTokenIterationPostDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. One actual SAME88 iteration is
partitioned into its native prefix, keyboard, echo and decision. Both firmware
services are extracted from this run, with no independent availability input.
The original full post, canonical key events and every low byte are outputs. -/
theorem admitted_token_iteration_actual_full_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before out : State} {world after : BiosWorld}
    {count scratch finish allowance : Nat} {events : List BiosEvent}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun current => current.ip=118)
      count before out world after events) :
    ∃ consumed key middle middleWorld remaining tailEvents,
      count=consumed+remaining ∧ 0<consumed ∧
      events=AssemblyReader.keyEvents (tokenReaderContext before) key++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118) remaining
        middle out middleWorld after tailEvents ∧
      GetTokenIterationPost semantic before middle key world middleWorld scratch token records finish ∧
      middleWorld.teletype=world.teletype++AssemblyReader.keyRequests (tokenReaderContext before) key ∧
      (∀ point : Address, TokenLowerProtected before point → middle.memory point=before.memory point) ∧
      Compatible middle middleWorld := by
  obtain ⟨auxiliary,frontCount,frontCost,frontTail,frontCode,frontPost,frontFrame,frontCompatible⟩ :=
    admitted_token_ready_prefix_four_six_suffix transport ready entry initial run
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    frontPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun frontPost.segments .cs).trans ready.cs
  have middleSs := (congrFun frontPost.segments .ss).trans ready.ss
  have layout : InterruptLayout (tokenLoopPrefixState auxiliary before) :=
    ⟨middleSs,by rw [middleSp]; have h:=ready.lower; omega,by rw [middleSp]; exact ready.upper⟩
  obtain ⟨witness,keyCount,keyEvents,keyCost,keyOrder,keyTail,keyPost,keyRep,keyToken,keyScan,keyCode,keyFrame,keyCompatible⟩ :=
    admitted_token_keyboard_observed_resources transport frontPost.represented frontPost.prefix frontPost.symbols
      ready.scratchHigh frontCode frontPost.entry layout middleCs
      (by intro symbol car cdr defined; rw [middleSp];
          have h:=ready.atomicSeparate symbol car cdr defined; omega)
      (by rw [middleSp]; have h:=ready.tableSeparate; omega)
      (by rw [frontPost.entry]; decide) frontCompatible frontTail
  have keySp : (iretData witness.exited).regs .sp=before.regs .sp := keyPost.stack.trans middleSp
  obtain ⟨echoConsumed,echoed,echoWorld,echoRemaining,tailEvents,echoCost,echoOrder,echoTail,echoPost,
      echoQueue,echoTeletype,echoFrame,echoCompatible⟩ :=
    admitted_token_echo_actual_full_lower_suffix transport keyRep keyToken keyScan ready.scratchHigh
      keyCode keyPost.entry ((congrFun keyPost.segments .cs).trans middleCs)
      ((congrFun keyPost.segments .ss).trans middleSs)
      (by rw [keySp]; exact ready.lower) (by rw [keySp]; exact ready.upper)
      (by intro symbol car cdr defined; rw [keySp]; exact ready.atomicSeparate symbol car cdr defined)
      (by rw [keySp]; exact ready.tableSeparate) keyCompatible keyTail
  obtain ⟨remaining,decisionCost,tail,lastCode,lastPost,lastPrefix,lastCompatible⟩ :=
    admitted_token_decision_full_suffix transport echoPost.code echoPost.entry echoCompatible echoTail
  have fullPost := token_iteration_post_of_actual_parts frontPost layout keyPost echoPost echoQueue lastPost lastCode
  have echoedOld : readByteReg echoed .al=readByteReg before .dl := by
    rw [echoPost.oldCharacter]
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [keyPost.registers .dx (by decide)]
    exact frontPost.pending
  have countSame : tokenDecisionCount (readByteReg echoed .al)=tokenDecisionCount (readByteReg before .dl) :=
    congrArg tokenDecisionCount echoedOld
  have keyedBx : (iretData witness.exited).regs .bx=before.regs .bx :=
    (keyPost.registers .bx (by decide)).trans (frontPost.registers .bx (by decide) (by decide) (by decide))
  let requests := characterRequests
    ⟨readByteReg (iretData witness.exited) .bh,readByteReg (iretData witness.exited) .bl⟩
    (readByteReg (iretData witness.exited) .al)
  have canonicalRequests : requests=AssemblyReader.keyRequests (tokenReaderContext before) witness.key := by
    dsimp only [requests]
    rw [get_token_keyboard_ascii keyPost]
    simp [characterRequests,AssemblyReader.keyRequests,tokenReaderContext,
      readByteReg,byteRegWord,byteRegHigh,keyedBx]
    split <;> rename_i choice <;> simp_all
  have eventOrder : events=AssemblyReader.keyEvents (tokenReaderContext before) witness.key++tailEvents := by
    rw [keyOrder,echoOrder]
    change (.keyboard witness.key::requests.map BiosEvent.teletype++tailEvents)=_
    rw [canonicalRequests]
    simp only [AssemblyReader.keyEvents,List.cons_append]
  have output : echoWorld.teletype=world.teletype++AssemblyReader.keyRequests (tokenReaderContext before) witness.key := by
    change echoWorld.teletype=witness.after.teletype++requests at echoTeletype
    rw [echoTeletype,keyPost.teletype,canonicalRequests]
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (tokenDecisionState echoed).memory point=before.memory point := by
    intro point protection
    have middleProtection : TokenLowerProtected (tokenLoopPrefixState auxiliary before) point := by
      unfold TokenLowerProtected
      rw [middleSp]
      exact protection
    have keyProtection : TokenLowerProtected (iretData witness.exited) point := by
      unfold TokenLowerProtected
      rw [keySp]
      exact protection
    rw [lastPost.memory]
    exact (echoFrame point keyProtection).trans ((keyFrame point middleProtection).trans (frontFrame point protection))
  let consumed := tokenLoopPrefixCount (readByteReg before .dl)+
    (witness.firmwareCount+2+(2+echoConsumed)+tokenDecisionCount (readByteReg before .dl))
  refine ⟨consumed,witness.key,tokenDecisionState echoed,echoWorld,remaining,tailEvents,
    ?_,?_,eventOrder,tail,fullPost,output,lowFrame,lastCompatible⟩
  · dsimp only [consumed]
    rw [countSame] at decisionCost
    omega
  · dsimp only [consumed]
    unfold tokenLoopPrefixCount
    split <;> omega

end SectorLisp.X86.FirmwareAdmittedTokenIterationObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenIterationObservedDraft.admitted_token_iteration_actual_full_suffix
namespace SectorLisp.X86.FirmwareAdmittedActualHaltDraft

open ContextualFirmwareDesignDraft

/-- An already halted actual admitted suffix is its zero-step constructor.
The active guard excludes CPU/service constructors at that SAME state. -/
theorem admitted_until_at_actual_halt {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (stopped : halt before) (run : AdmittedBiosUntil Protected halt count before out world after events) :
    count=0 ∧ out=before ∧ after=world ∧ events=[] := by
  cases run with
  | done endpoint => exact ⟨rfl,rfl,rfl,rfl⟩
  | cpu active step frame tail => exact False.elim (active stopped)
  | service active call tail => exact False.elim (active stopped)

end SectorLisp.X86.FirmwareAdmittedActualHaltDraft

#print axioms SectorLisp.X86.FirmwareAdmittedActualHaltDraft.admitted_until_at_actual_halt
namespace SectorLisp.X86.FirmwareAdmittedTokenFiniteObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenIterationObservedDraft FirmwareAdmittedActualHaltDraft

/- NONIMPORT / SOURCE_ONLY. Strong induction decreases the remaining count
of the original actual SAME88→118 run. Iteration109 supplies its actual services,
positive consumed count and canonical events, without firmware availability or
a preselected scanner result. All RAM and Reader token post fields survive. -/
theorem admitted_token_finite_actual_observed_scan
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before out : State} {world after : BiosWorld}
    {count scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish world.keys.length)
    (entry : before.ip=88) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected (fun st => st.ip=118) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) token world.keys=some result ∧
      GetTokenScanPost semantic before out after scratch records finish result ∧
      (∃ front, result.token=front++[tokenSavedByte out]) ∧ 32<(tokenSavedByte out).toNat ∧
      events=(world.keys.take result.consumed).flatMap (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      (∀ point : Address, TokenLowerProtected before point → out.memory point=before.memory point) ∧
      Compatible out after := by
  induction count using Nat.strongRecOn generalizing semantic before out world after token events with
  | ind count ih =>
    obtain ⟨consumed,key,middle,middleWorld,remaining,tailEvents,cost,positive,eventOrder,
        tailRun,post,output,iterationFrame,middleCompatible⟩ :=
      admitted_token_iteration_actual_full_suffix transport ready entry initial run
    have readyForStep : TokenLoopReady semantic before scratch token records finish (middleWorld.keys.length+1) := by
      simpa only [post.queue,List.length_cons] using ready
    have nextReady := get_token_iteration_ready (remaining := middleWorld.keys.length) readyForStep post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · have nextEntry : middle.ip=88 := post.entry.trans keepScanning
      obtain ⟨next,nextObserved,tailPost,tailSaved,tailNonspace,tailTrace,tailFrame,compatible⟩ :=
        ih remaining (by omega) (semantic := keyboardEchoState semantic key) (before := middle)
          (out := out) (world := middleWorld) (after := after)
          (token := appendTokenByte (readByteReg before .dl) token) (events := tailEvents)
          nextReady nextEntry middleCompatible tailRun
      have normalizedObserved : scanToken (normalizeEchoByte key.ascii)
          (appendTokenByte (readByteReg before .dl) token) middleWorld.keys=some next := by
        rw [←post.newCharacter]
        exact nextObserved
      have finalObserved : scanToken (readByteReg before .dl) token world.keys=
          some {next with consumed := next.consumed+1} := by
        rw [post.queue,scan_token_more (readByteReg before .dl) token key middleWorld.keys keepScanning,
          normalizedObserved] <;> rfl
      have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
          loadWord out .ss offset=loadWord before .ss offset := by
        intro offset above bound
        have middleAbove : (middle.regs .sp).toNat≤offset.toNat := by rw [post.stack]; exact above
        exact (tailPost.caller offset middleAbove bound).trans (post.caller offset above bound)
      have finalPost : GetTokenScanPost semantic before out after scratch records finish
          {next with consumed := next.consumed+1} :=
        ⟨tailPost.entry,tailPost.ready,tailPost.pending,tailPost.cache,tailPost.remaining,
          tailPost.stack.trans post.stack,tailPost.segments.trans post.segments,
          tailPost.direction.trans post.direction,tailPost.interrupt.trans post.interrupt,
          tailPost.trap.trans post.trap,caller,by
            intro reg notAx notDx notSp notBp notSi notDi
            exact (tailPost.registers reg notAx notDx notSp notBp notSi notDi).trans
              (post.registers reg notAx notDx notSp notBp notSi notDi)⟩
      have finalTrace : events=(world.keys.take (next.consumed+1)).flatMap
          (AssemblyReader.keyEvents (tokenReaderContext before)) := by
        rw [eventOrder,tailTrace,get_token_iteration_context post,post.queue]
        rfl
      have finalFrame : ∀ point : Address, TokenLowerProtected before point →
          out.memory point=before.memory point := by
        intro point protection
        have middleProtection : TokenLowerProtected middle point := by
          unfold TokenLowerProtected
          rw [post.stack]
          exact protection
        exact (tailFrame point middleProtection).trans (iterationFrame point protection)
      exact ⟨_,finalObserved,finalPost,tailSaved,tailNonspace,finalTrace,finalFrame,compatible⟩
    · have stopEntry : middle.ip=118 := post.entry.trans (token_decision_stop_target keepScanning)
      obtain ⟨zero,endpoint,worldSame,eventsEmpty⟩ := admitted_until_at_actual_halt stopEntry tailRun
      subst remaining
      subst out
      subst after
      subst tailEvents
      have finalObserved : scanToken (readByteReg before .dl) token world.keys=
          some ⟨appendTokenByte (readByteReg before .dl) token,normalizeEchoByte key.ascii,key,middleWorld.keys,1⟩ := by
        rw [post.queue,scan_token_stop (readByteReg before .dl) token key middleWorld.keys keepScanning]
      have finalPost : GetTokenScanPost semantic before middle middleWorld scratch records finish
          ⟨appendTokenByte (readByteReg before .dl) token,normalizeEchoByte key.ascii,key,middleWorld.keys,1⟩ :=
        ⟨stopEntry,nextReady,post.newCharacter,post.cache,rfl,post.stack,post.segments,
          post.direction,post.interrupt,post.trap,post.caller,post.registers⟩
      have saved := get_token_iteration_saved_tail post keepScanning
      have finalTrace : events=(world.keys.take 1).flatMap
          (AssemblyReader.keyEvents (tokenReaderContext before)) := by
        rw [post.queue]
        change events=AssemblyReader.keyEvents (tokenReaderContext before) key++[]
        exact eventOrder
      exact ⟨_,finalObserved,finalPost,⟨token,saved.1⟩,saved.2,finalTrace,iterationFrame,middleCompatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenFiniteObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenFiniteObservedDraft.admitted_token_finite_actual_observed_scan
namespace SectorLisp.X86.FirmwareAdmittedTokenReturnObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. The native CPU-head draft must be
loaded separately. This consumes the supplied SAME original-parent natural-SP
run at118. It does not retarget an IP118 scanner run into a caller run. -/
theorem admitted_token_return_three_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State}
    {scratch finish allowance count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {world after : BiosWorld} {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=118) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn before) out world after events ∧
      ArchitectureCore.Steps 3 before (getTokenReturn before) ∧
      GetTokenReturnPost semantic before (getTokenReturn before) scratch token ∧
      (getTokenReturn before).regs .sp=original.regs .sp ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn before).memory point=before.memory point) ∧
      Compatible (getTokenReturn before) world := by
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  have upper := ready.upper
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,show (2 : Word).toNat=2 from by decide,
    show (4 : Word).toNat=4 from by decide] at stackNumber
  have bounded : (before.regs .sp).toNat≤(original.regs .sp).toNat := by omega
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail,firstCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport ready.code .terminate entry active initial run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .terminate) 2 before=
      getTokenTerminate before := rfl
  simp only [getTokenSiteLength] at firstTail firstCompatible
  rw [firstFixed] at firstTail firstCompatible
  have termPost := (get_token_terminate_execution ready.code entry world).2.2.1
  have termCode := get_token_terminate_code ready.code ready.cs ready.representation.heap.ds
    (by have high := ready.heapSeparate; omega)
  have termSp : (getTokenTerminate before).regs .sp=before.regs .sp :=
    congrFun termPost.registers .sp
  have termActive : ¬(original.regs .sp).toNat<((getTokenTerminate before).regs .sp).toNat := by
    rw [termSp]
    exact active
  obtain ⟨secondAux,secondCount,secondCost,secondFrame,secondTail,secondCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport termCode .restore termPost.entry
      termActive firstCompatible firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .restore) 1
      (getTokenTerminate before)=getTokenRestore before := rfl
  simp only [getTokenSiteLength] at secondTail secondCompatible
  rw [secondFixed] at secondTail secondCompatible
  have restoreCode : RuntimeCodeLoaded (getTokenRestore before) := termCode
  have restoreEntry : (getTokenRestore before).ip=121 := by
    change (getTokenTerminate before).ip+1=121
    rw [termPost.entry]
    rfl
  have restoreSp : (getTokenRestore before).regs .sp=before.regs .sp := termSp
  have restoreActive : ¬(original.regs .sp).toNat<((getTokenRestore before).regs .sp).toNat := by
    rw [restoreSp]
    exact active
  obtain ⟨thirdAux,remaining,thirdCost,thirdFrame,tail,compatible⟩ :=
    admitted_token_until_cpu_head_compatible transport restoreCode .returned restoreEntry
      restoreActive secondCompatible secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .returned) 1
      (getTokenRestore before)=getTokenReturn before := rfl
  simp only [getTokenSiteLength] at tail compatible
  rw [thirdFixed] at tail compatible
  have full := get_token_return_execution ready.representation ready.prefix ready.destination zero
    ready.code entry ready.cs ready.ss ready.heapSeparate ready.upper world
  have returnedStack : (getTokenReturn before).regs .sp=original.regs .sp := by
    rw [full.2.2.1.stack,stack]
    exact intern_saved_stack_pop (original.regs .sp)
  have frame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn before).memory point=before.memory point := by
    intro point protection
    exact get_token_return_lower_frame ready entry zero full.1 world protection
  exact ⟨remaining,by omega,tail,full.1,full.2.2.1,returnedStack,frame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedTokenReturnObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenReturnObservedDraft.admitted_token_return_three_parent_suffix
namespace SectorLisp.X86.FirmwareAdmittedTokenFullParentObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenParentScannerCutDraft FirmwareAdmittedTokenFiniteObservedDraft
open FirmwareAdmittedTokenReturnObservedDraft

/- SOURCE_ONLY / UNCOMPILED. First cut the actual original parent trace,
then calibrate that constructed SAME IP118 scan using the explicitly qualified
finite-observation chain. Finally consume the real118/120/121 parent suffix.
No constructive execution is inverted and no scanner/return endpoint is input. -/
theorem admitted_token_full_parent_observed_scan_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State} {world after : BiosWorld}
    {count scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {events : List BiosEvent}
    (ready : TokenLoopReady semantic before scratch token records finish world.keys.length)
    (entry : before.ip=88) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+3+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken (readByteReg before .dl) token world.keys=some result ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        scanCount before stopped world middleWorld scanEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        scanCount before stopped world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn stopped) out middleWorld after tailEvents ∧
      GetTokenScanPost semantic before stopped middleWorld scratch records finish result ∧
      GetTokenReturnPost (keyboardEchoState semantic result.cache) stopped
        (getTokenReturn stopped) scratch result.token ∧
      (∃ front, result.token=front++[tokenSavedByte stopped]) ∧
      32<(tokenSavedByte stopped).toNat ∧
      scanEvents=(world.keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      (getTokenReturn stopped).regs .sp=original.regs .sp ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      Compatible (getTokenReturn stopped) middleWorld ∧
      ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) := by
  obtain ⟨scanCount,returnCount,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      scanUntil,parentPrefix,parentTail,stoppedCompatible,stoppedSp⟩ :=
    admitted_token_parent_actual_first_ip118_cut transport ready entry stack initial run
  obtain ⟨result,computed,scanPost,saved,nonspace,scanTrace,scanFrame,scanCompatible⟩ :=
    admitted_token_finite_actual_observed_scan transport ready entry initial scanUntil
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [scanPost.registers .bx (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    exact zero
  have stoppedSaved : stopped.regs .sp=original.regs .sp-2 := scanPost.stack.trans stack
  obtain ⟨remaining,returnCost,tail,returnSteps,returnPost,returnedStack,returnFrame,compatible⟩ :=
    admitted_token_return_three_parent_suffix transport scanPost.ready scanPost.entry
      stoppedZero stoppedSaved scanCompatible parentTail
  have lowFrame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point protection
    have stoppedProtection : TokenLowerProtected stopped point := by
      unfold TokenLowerProtected
      rw [scanPost.stack]
      exact protection
    exact (returnFrame point stoppedProtection).trans (scanFrame point protection)
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,
    by omega,eventOrder,computed,scanUntil,parentPrefix,tail,scanPost,returnPost,saved,nonspace,
    scanTrace,returnedStack,lowFrame,compatible,returnSteps⟩

end SectorLisp.X86.FirmwareAdmittedTokenFullParentObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenFullParentObservedDraft.admitted_token_full_parent_observed_scan_return

namespace SectorLisp.X86.FirmwareAdmittedTokenEntryParentObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedTokenCpuObservedDraft FirmwareAdmittedTokenFullParentObservedDraft

/- SOURCE_ONLY / UNCOMPILED. The actual MOV86 initializes DI from CX.
Original resources derive LoopReady, then the actual parent scanner/return
consumer derives its token result and full caller post. No firmware supply,
semantic successful scan, chosen endpoint or output frame is an input. -/
theorem admitted_token_entry_full_parent_observed_scan_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State}
    {world after : BiosWorld} {count finish : Nat} {records : List (Nat × List Byte)}
    {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (zero : readByteReg before .bh=0) (stack : before.regs .sp=original.regs .sp-2)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+4+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        (1+scanCount) before stopped world middleWorld scanEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (1+scanCount) before stopped world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn stopped) out middleWorld after tailEvents ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) middleWorld
        (32768+4*semantic.data.next) records finish result ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache ∧
      scanEvents=(world.keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) ∧
      (getTokenReturn stopped).regs .sp=original.regs .sp ∧
      (∀ point : Address, TokenLowerProtected before point →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      Compatible (getTokenReturn stopped) middleWorld ∧
      ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) ∧
      (readByteReg (getTokenReturn stopped) .al=40 ↔ result.token=[40]) := by
  have two : (2 : Word).toNat=2 := by decide
  have stackNumber := congrArg BitVec.toNat stack
  have originalBound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at stackNumber
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨auxiliary,firstCount,firstCost,firstFrame,firstTail,firstCompatible⟩ :=
    admitted_token_until_cpu_head_compatible transport code .enter entry active initial run
  have fixed : RuntimeCore.execute auxiliary (getTokenSiteInstruction .enter) 2 before=
      getTokenEnter before := rfl
  simp only [getTokenSiteLength] at firstFrame firstTail firstCompatible
  rw [fixed] at firstFrame firstTail firstCompatible
  have firstStep : RuntimeCore.Step before (getTokenEnter before) :=
    ⟨auxiliary,by simpa only [getTokenSiteLength,fixed] using get_token_site_step code .enter entry auxiliary⟩
  have pre := (get_token_enter_execution code entry world).2.2.2.1
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  have enteredStack : (getTokenEnter before).regs .sp=before.regs .sp := pre.registers .sp (by decide)
  have enteredSaved : (getTokenEnter before).regs .sp=original.regs .sp-2 := enteredStack.trans stack
  have enteredZero : readByteReg (getTokenEnter before) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false,ite_true]
    rw [pre.registers .bx (by decide)]
    exact zero
  obtain ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      computed,scanUntil,parentPrefix,tail,scanPost,returnPost,saved,nonspace,scanTrace,
      returnedStack,lowFrame,compatible,returnSteps⟩ :=
    admitted_token_full_parent_observed_scan_return transport ready pre.entry enteredZero
      enteredSaved firstCompatible firstTail
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,Bool.false_eq_true,ite_false,ite_true]
    rw [pre.registers .dx (by decide)]
  have beforeComputed : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [← pending]
    exact computed
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [scanPost.registers .bx (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    exact enteredZero
  have post := (get_token_scan_finish_execution scanPost stoppedZero).2.2
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter before).regs .sp).toNat≤offset.toNat := by
      rw [enteredStack]
      exact above
    have earlier : loadWord (getTokenEnter before) .ss offset=loadWord before .ss offset := by
      simp only [loadWord,pre.memory,pre.segments]
    exact (post.caller offset enteredAbove bound).trans earlier
  have returned : (getTokenReturn stopped).ip=loadWord before .ss (before.regs .sp) := by
    rw [post.returned,enteredStack]
    simp only [loadWord,pre.memory,pre.segments]
  have fullPost : GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) middleWorld
      (32768+4*semantic.data.next) records finish result :=
    ⟨post.representation,post.tokenRep,post.symbols,post.code,post.character,post.cache,post.pending,
      post.remaining,returned,by rw [post.stack,enteredStack],post.destination,
      post.segments.trans pre.segments,
      post.direction.trans (congrArg (fun flags => flags.direction) pre.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) pre.flags),caller,
      (fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (pre.registers reg notDi))⟩
  have wholeScan : AdmittedBiosUntil Protected (fun current => current.ip=118)
      (1+scanCount) before stopped world middleWorld scanEvents :=
    by simpa only [Nat.add_comm] using
      (AdmittedBiosUntil.cpu (by rw [entry]; decide) firstStep firstFrame scanUntil)
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      (1+scanCount) before stopped world middleWorld scanEvents :=
    by simpa only [Nat.add_comm] using
      (AdmittedBiosPrefix.cpu active firstStep firstFrame parentPrefix)
  have beforeTrace : scanEvents=(world.keys.take result.consumed).flatMap
      (AssemblyReader.keyEvents (tokenReaderContext before)) := by
    have context : tokenReaderContext (getTokenEnter before)=tokenReaderContext before := by
      unfold tokenReaderContext
      simp only [readByteReg,byteRegWord,byteRegHigh,pre.registers .bx (by decide)]
    rw [context] at scanTrace
    exact scanTrace
  have beforeFrame : ∀ point : Address, TokenLowerProtected before point →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point protection
    have enteredProtection : TokenLowerProtected (getTokenEnter before) point := by
      unfold TokenLowerProtected
      rw [enteredStack]
      exact protection
    exact (lowFrame point enteredProtection).trans (congrFun pre.memory point)
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,
    by omega,eventOrder,beforeComputed,wholeScan,wholePrefix,tail,fullPost,
    scan_token_nonempty beforeComputed,scan_token_last_key beforeComputed,beforeTrace,
    returnedStack,beforeFrame,compatible,returnSteps,
    get_token_reader_left_parenthesis beforeComputed
      (get_token_return_saved_character fullPost saved)⟩

end SectorLisp.X86.FirmwareAdmittedTokenEntryParentObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenEntryParentObservedDraft.admitted_token_entry_full_parent_observed_scan_return
