import SectorLisp.X86.PrintNameEmptyFirstReturn
import SectorLisp.X86.PrintNameHeadObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

/-- Every actual complete name-loop first-SP-return refines the represented
byte-list name. Induction uses the same observed remaining trace after each
real head iteration; firmware preservation is explicit, while no selected
firmware, successful callee result, output or instruction count is assumed.
The complete caller/stack/source/AX/DX/frame post and ordered BIOS events are
derived for the actual endpoint and actual world. -/
theorem print_name_observed_first_return (environment : PrintFirmwareAssumptions)
    (name : List Byte) {context : PrintContext} :
    ∀ {before out : State} {world after : BiosWorld} {offset count : Nat}
      {events : List BiosEvent},
      RuntimeCodeLoaded before → before.ip=174 →
      before.segments .cs=0x7c0 → before.segments .ds=0x7c0 → before.segments .ss=0x7c0 →
      before.flags.direction=false → 520≤(before.regs .sp).toNat →
      (before.regs .sp).toNat+1<32768 → PrintContextRep context before →
      SymbolName before offset name → before.regs .si=BitVec.ofNat 16 offset →
      offset+name.length<(before.regs .sp).toNat-8 →
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintNamePost context name before out world after ∧
      events=(nameRequests context name).map BiosEvent.teletype ∧
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after events := by
  induction name with
  | nil =>
    intro before out world after offset count events code entry cs ds ss direction lower upper
      rep represented source separate observed
    obtain ⟨auxiliary,exactCount,actualOut,eventsEmpty,post,cpu,bios⟩ :=
      print_name_empty_observed_first_return code entry direction upper rep represented source observed
    exact ⟨post,by simpa only [nameRequests,List.flatMap_nil,List.map_nil] using eventsEmpty,cpu,bios⟩
  | cons byte rest ih =>
    intro before out world after offset count events code entry cs ds ss direction lower upper
      rep represented source separate observed
    obtain ⟨headCount,remaining,middle,middleWorld,headEvents,tailEvents,countPartition,eventPartition,
      headEventsSound,remainingRun,headCpu,headBios,headPost,wholeName,tailName,tailSource,headQueue,headOutput⟩ :=
      print_name_head_observed_segment environment code entry cs ds ss direction lower upper rep represented
        source separate observed
    have middleCS : middle.segments .cs=0x7c0 := (congrFun headPost.segments .cs).trans cs
    have middleDS : middle.segments .ds=0x7c0 := (congrFun headPost.segments .ds).trans ds
    have middleSS : middle.segments .ss=0x7c0 := (congrFun headPost.segments .ss).trans ss
    have middleDirection : middle.flags.direction=false := headPost.direction.trans direction
    have tailSeparate : offset+1+rest.length<(middle.regs .sp).toNat-8 := by
      rw [headPost.stack]
      simp only [List.length_cons] at separate
      omega
    have tailRun : BiosExecutionUntil
        (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle out middleWorld after tailEvents := by
      simpa only [headPost.stack] using remainingRun
    obtain ⟨tailPost,tailEventsSound,tailCpu,tailBios⟩ :=
      ih (before := middle) (out := out) (world := middleWorld) (after := after)
        (offset := offset+1) (count := remaining) (events := tailEvents)
        headPost.code headPost.entry middleCS middleDS middleSS middleDirection
        (by rw [headPost.stack]; exact lower) (by rw [headPost.stack]; exact upper)
        headPost.context tailName tailSource tailSeparate tailRun
    have saved : loadWord middle .ss (before.regs .sp)=loadWord before .ss (before.regs .sp) :=
      print_name_caller_word headPost.segments ss headPost.bytes (Nat.le_refl _) upper
    have returned : out.ip=loadWord before .ss (before.regs .sp) := by
      rw [tailPost.returned,headPost.stack]
      exact saved
    have stack : out.regs .sp=before.regs .sp+2 := by
      rw [tailPost.stack,headPost.stack]
    have widths : (1 : Word)+BitVec.ofNat 16 (rest.length+1)=
        BitVec.ofNat 16 ((byte::rest).length+1) := by
      change BitVec.ofNat 16 1+BitVec.ofNat 16 (rest.length+1)= _
      rw [BitVec.ofNat_add_ofNat]
      congr 1
      simp only [List.length_cons]
      omega
    have sourceOut : out.regs .si=before.regs .si+BitVec.ofNat 16 ((byte::rest).length+1) := by
      rw [tailPost.source,headPost.source,BitVec.add_assoc,widths]
    have pair : printRegistersOf out=nameRegisters (byte::rest) (printRegistersOf before) := by
      simpa only [nameRegisters,headPost.pair] using tailPost.pair
    have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
      intro reg notAx notDx notSi notSp
      exact (tailPost.registers reg notAx notDx notSi notSp).trans
        (headPost.registers reg notAx notDx notSi notSp)
    have bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point := by
      intro point protection
      exact (tailPost.bytes point (print_name_protection_transport headPost.stack protection)).trans
        (headPost.bytes point protection)
    have output : after.teletype=world.teletype++nameRequests context (byte::rest) := by
      rw [tailPost.teletype,headOutput]
      simp only [nameRequests,List.flatMap_cons,List.append_assoc]
    have post : PrintNamePost context (byte::rest) before out world after :=
      ⟨returned,stack,sourceOut,pair,tailPost.context,tailPost.code,
        tailPost.segments.trans headPost.segments,tailPost.direction.trans headPost.direction,
        tailPost.interrupt.trans headPost.interrupt,tailPost.trap.trans headPost.trap,
        registers,bytes,tailPost.queue.trans headQueue,output⟩
    have eventsSound : events=(nameRequests context (byte::rest)).map BiosEvent.teletype := by
      rw [eventPartition,headEventsSound,tailEventsSound]
      simp only [nameRequests,List.flatMap_cons,List.map_append]
    exact ⟨post,eventsSound,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_observed_first_return
