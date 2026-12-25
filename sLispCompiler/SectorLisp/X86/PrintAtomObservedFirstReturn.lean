import SectorLisp.X86.PrintAtomProcedure
import SectorLisp.X86.PrintNameObservedFirstReturn

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private theorem atom_context_frame {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Every actual atom PrintObject170 first return takes the real TEST/JS
classification with its observed AF choice, then the same represented174 name
loop. Complete name/caller/raw-register frames and semantic events are derived
for that actual endpoint; a successful child/output or chosen AF is not supplied. -/
theorem print_atom_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {offset count : Nat} {name : List Byte} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintNamePost context name before out world after ∧
    events=(nameRequests context name).map BiosEvent.teletype ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events := by
  have bound : (before.regs .si).toNat<32768 := by
    rw [source]
    simp only [BitVec.toNat_ofNat]
    have nameBound := represented.bound
    omega
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨pointerAuxiliary,remaining,cost,tail,loopCode,frame⟩ :=
    print_pointer_bounded_until_dispatch code entry (Nat.le_refl _) excluded observed
  have atLoop := print_pointer_dispatch_ip pointerAuxiliary entry bound
  have loopCS : (printPointerDispatch pointerAuxiliary before).segments .cs=0x7c0 :=
    (congrFun frame.segments .cs).trans cs
  have loopDS : (printPointerDispatch pointerAuxiliary before).segments .ds=0x7c0 :=
    (congrFun frame.segments .ds).trans ds
  have loopSS : (printPointerDispatch pointerAuxiliary before).segments .ss=0x7c0 :=
    (congrFun frame.segments .ss).trans ss
  have loopDirection : (printPointerDispatch pointerAuxiliary before).flags.direction=false :=
    frame.direction.trans direction
  have loopSource : (printPointerDispatch pointerAuxiliary before).regs .si=BitVec.ofNat 16 offset :=
    (congrFun frame.registers .si).trans source
  have loopContext := atom_context_frame rep (congrFun frame.registers .bx)
  have loopName := print_control_name represented frame
  have loopRun : BiosExecutionUntil
      (fun current => ((printPointerDispatch pointerAuxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printPointerDispatch pointerAuxiliary before) out world after events := by
    simpa only [frame.registers] using tail
  obtain ⟨post,eventSound,cpu,bios⟩ :=
    print_name_observed_first_return environment name
      (before := printPointerDispatch pointerAuxiliary before) (out := out)
      (world := world) (after := after) (offset := offset) (count := remaining) (events := events)
      loopCode atLoop loopCS loopDS loopSS loopDirection
      (by rw [frame.registers]; exact lower) (by rw [frame.registers]; exact upper)
      loopContext loopName loopSource (by rw [frame.registers]; exact separate) loopRun
  exact ⟨print_control_name_post frame post,eventSound,bios_until_steps observed,bios_until_raw observed⟩

/-- The actual170 atom first-return result realizes PRINT for the same named
atom, including raw AX/DX semantics, using the original represented name and
symbol lookup. No semantic result is assumed of the actual endpoint. -/
theorem print_atom_observed_semantic_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {offset count : Nat} {name : List Byte} {events : List BiosEvent}
    (semantic : AssemblyLisp.EvalState) (names : SymbolNames) (lookup : names offset=some name)
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintNamePost context name before out world after ∧
    events=(nameRequests context name).map BiosEvent.teletype ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
    PrintObject context semantic names (.atom offset) (printRegistersOf before)
      (printRegistersOf out) (nameRequests context name) := by
  obtain ⟨post,eventSound,cpu,bios⟩ :=
    print_atom_observed_first_return environment code entry cs ds ss direction lower upper
      rep represented source separate observed
  have meaning : PrintObject context semantic names (.atom offset) (printRegistersOf before)
      (printRegistersOf out) (nameRequests context name) := by
    rw [post.pair]
    exact .atom lookup represented.nonzero
  exact ⟨post,eventSound,cpu,bios,meaning⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_atom_observed_first_return
#print axioms SectorLisp.X86.print_atom_observed_semantic_first_return
