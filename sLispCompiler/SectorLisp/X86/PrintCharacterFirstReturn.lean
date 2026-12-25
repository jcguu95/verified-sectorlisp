import SectorLisp.X86.PrintObservedFirmwareEnvironment
import SectorLisp.X86.PutCharCrBoundedUntil
import SectorLisp.X86.PrintCharacterBios
import SectorLisp.X86.BiosExecutionFirstStop

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def printCharacterFirmwareCount {before : State} {world : BiosWorld} :
    PrintCharacterFirmware before world → Nat
  | .single _ video => video.firmwareCount+7
  | .cr _ first _ second => first.firmwareCount+second.firmwareCount+13

private theorem character_request_of_rep {context : PrintContext} {before : State}
    (rep : PrintContextRep context before) :
    teletypeRequest before=⟨readByteReg before .al,context.page,context.color⟩ := by
  unfold teletypeRequest
  rw [rep.page,rep.color]

private theorem character_return_crossed {before returned : State}
    (stack : returned.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+1<32768) :
    (before.regs .sp).toNat<(returned.regs .sp).toNat := by
  rw [stack]
  change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
  omega

/-- Every actual first-SP-return149 path realizes the character semantics and
the complete original caller/queue/code/byte frame. Both finite firmware bodies
and any LF XOR AF are extracted from the observed run. No endpoint118, supplied
printer result, matching observed count or external no-stop guard is assumed. -/
theorem print_character_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before)
    (run : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ firmware : PrintCharacterFirmware before world,
      count=printCharacterFirmwareCount firmware ∧
      events=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype ∧
      PrintCharacterPost context before out world after ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      observeBiosEvents world events=some after := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  have firstAssumption := environment.teletype before world code entry cs layout.ss layout.lower layout.upper
  have moved := put_char_request_frame before
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,remaining,tailEvents,countEqual,eventEqual,tail,crPost⟩ :=
      put_char_bounded_until_cr code entry (Nat.le_refl _) excluded layout cs cr firstAssumption
        (fun first auxiliary => print_observed_lf_assumption environment code entry cs layout.ss
          layout.lower layout.upper cr first auxiliary) run
    have crossed := character_return_crossed crPost.stack layout.upper
    obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail crossed
    cases sameOut
    cases sameAfter
    rw [remainingZero,Nat.add_zero] at countEqual
    rw [tailEmpty] at eventEqual
    have crPrefixTrace := put_char_cr_prefix_execution code entry cs requestLayout cr
      first.valid first.firmware first.returned first.service first.abi auxiliary
    have post := print_character_cr_post rep cr crPrefixTrace.2.2.character crPost
    have firstEq := crPost.firstRequest.trans (character_request_of_rep rep)
    have secondEq : second.request=⟨BitVec.ofNat 8 10,context.page,context.color⟩ := by
      rw [crPost.secondRequest,character_request_of_rep rep]
    have eventSound : events=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype := by
      rw [firstEq,secondEq] at eventEqual
      simpa only [characterRequests,if_pos cr,List.map_cons,List.map_nil] using eventEqual
    refine ⟨.cr cr first auxiliary second,?_,eventSound,post,bios_until_steps run,bios_until_raw run,
      bios_execution_observed (bios_until_raw run)⟩
    simpa only [printCharacterFirmwareCount] using countEqual
  · obtain ⟨video,videoCount,videoEvents,videoEqual,eventList,videoTail,videoPost,videoCode⟩ :=
      put_char_bounded_until_entry_witness code entry (Nat.le_refl _) excluded layout cs firstAssumption run
    have afterNotCr : readByteReg (iretData video.exited) .al≠BitVec.ofNat 8 13 := by
      rw [put_char_trace_character videoPost]
      exact cr
    have videoBound : ((iretData video.exited).regs .sp).toNat≤(before.regs .sp).toNat := by
      simpa only [videoPost.stack,moved.2.2.2.2.2 .sp (by decide)] using
        Nat.le_refl (before.regs .sp).toNat
    obtain ⟨remaining,returnEqual,tail,returnCode,returnPost⟩ :=
      put_char_bounded_until_return videoCode videoPost.entry videoBound excluded afterNotCr videoTail
    have execution := put_char_single_execution code entry cs requestLayout cr
      video.valid video.firmware video.returned video.service video.abi
    have singlePost := execution.2.2
    have crossed := character_return_crossed singlePost.stack layout.upper
    obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail crossed
    cases sameOut
    cases sameAfter
    have actualCount : count=video.firmwareCount+7 := by omega
    rw [tailEmpty] at eventList
    have post := print_character_single_post rep cr singlePost
    have requestEq := singlePost.request.trans (character_request_of_rep rep)
    have eventSound : events=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype := by
      rw [requestEq] at eventList
      simpa only [characterRequests,if_neg cr,List.map_cons,List.map_nil] using eventList
    refine ⟨.single cr video,?_,eventSound,post,bios_until_steps run,bios_until_raw run,
      bios_execution_observed (bios_until_raw run)⟩
    simpa only [printCharacterFirmwareCount] using actualCount

/-- The explicit availability/preservation environment derives finite actual
PutChar first-return execution, and every actual first-return path has the same
character semantics and complete caller frame. Firmware timings/AF/CPU output
states need not be identical across paths; the semantic output is proved for all. -/
theorem print_character_first_return_refines (environment : PrintObservedFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) :
    ∃ count out after,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      (∀ actualCount actual next events,
        BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          actualCount before actual world next events →
        PrintCharacterPost context before actual world next ∧
        events=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
  obtain ⟨firmware⟩ := print_firmware_character (world := world) environment.supply code entry cs layout.ss
    layout.lower layout.upper false
  obtain ⟨fullCount,fullOut,fullAfter,fullCpu,fullBios,fullPost⟩ :=
    print_character_realizes (world := world) code entry layout cs rep firmware
  have crossed := character_return_crossed fullPost.stack layout.upper
  obtain ⟨count,out,after,events,bounded,first,cpu,raw⟩ := bios_execution_first_stop_exists
    (halt := fun current : State => (before.regs .sp).toNat < (current.regs .sp).toNat) fullBios crossed
  obtain ⟨actualFirmware,cost,eventSound,post,actualCpu,actualBios,observation⟩ :=
    print_character_observed_first_return environment.preservation code entry layout cs rep first
  have firstSound := first
  rw [eventSound] at firstSound
  have rawSound := raw
  rw [eventSound] at rawSound
  refine ⟨count,out,after,firstSound,post,cpu,rawSound,?_⟩
  intro actualCount actual next events observed
  obtain ⟨firmware,cost,eventSound,post,cpu,raw,observation⟩ :=
    print_character_observed_first_return environment.preservation code entry layout cs rep observed
  exact ⟨post,eventSound⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_character_observed_first_return
#print axioms SectorLisp.X86.print_character_first_return_refines
