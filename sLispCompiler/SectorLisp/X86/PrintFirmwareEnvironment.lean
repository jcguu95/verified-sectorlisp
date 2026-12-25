import SectorLisp.X86.PrintAtomProcedure
import SectorLisp.X86.PrintListClose

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- One independent environment condition for the real PutChar149 states:
finite teletype firmware, service observation and the existing ABI. It refers
to actual code/segments/stack bounds, never to a Lisp value, expected printer
return, name output or completed interpreter execution. -/
structure PrintFirmwareEnvironment : Prop where
  teletype : ∀ (before : State) (world : BiosWorld), RuntimeCodeLoaded before → before.ip=149 →
    before.segments .cs=0x7c0 → before.segments .ss=0x7c0 →
    518≤(before.regs .sp).toNat → (before.regs .sp).toNat+1<32768 →
    Nonempty (TeletypeFirmwareWitness (putCharRequestState before) world)

private theorem printer_request_layout {before : State} (layout : InterruptLayout before) :
    InterruptLayout (putCharRequestState before) := by
  have moved := put_char_request_frame before
  exact ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
    by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
    by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩

/-- The common environment supplies both non-CR and CR/LF character paths.
For CR the second request state and its resources are derived from the first
actual serviced run and XOR instruction, rather than separately assumed. -/
theorem print_firmware_character (environment : PrintFirmwareEnvironment)
    {before : State} {world : BiosWorld} (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (auxiliary : Bool) : Nonempty (PrintCharacterFirmware before world) := by
  obtain ⟨first⟩ := environment.teletype before world code entry cs ss lower upper
  by_cases cr : readByteReg before .al=BitVec.ofNat 8 13
  · have layout : InterruptLayout before := ⟨ss,lower,upper⟩
    have actual := put_char_cr_prefix_execution code entry cs (printer_request_layout layout) cr
      first.valid first.firmware first.returned first.service first.abi auxiliary
    have post := actual.2.2
    have lfCS : (putCharLfStart auxiliary first.exited).segments .cs=0x7c0 :=
      (congrFun post.segments .cs).trans cs
    have lfSS : (putCharLfStart auxiliary first.exited).segments .ss=0x7c0 :=
      (congrFun post.segments .ss).trans ss
    have lfLower : 518≤((putCharLfStart auxiliary first.exited).regs .sp).toNat := by
      rw [post.stack]
      exact lower
    have lfUpper : ((putCharLfStart auxiliary first.exited).regs .sp).toNat+1<32768 := by
      rw [post.stack]
      exact upper
    obtain ⟨second⟩ := environment.teletype (putCharLfStart auxiliary first.exited) first.after
      post.code post.entry lfCS lfSS lfLower lfUpper
    exact ⟨.cr cr first auxiliary second⟩
  · exact ⟨.single cr first⟩

/-- Name-loop finite firmware availability is a consequence of the common
149 environment and the actual167 CALL save; it is not another independent
printer termination assumption. -/
theorem print_firmware_name_supply (environment : PrintFirmwareEnvironment) (auxiliary : Bool) :
    PrintNameFirmwareSupply := by
  constructor
  intro before world code entry cs ss lower upper
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  exact print_firmware_character environment calledCode calledIp cs ss
    (by rw [registers.1,decrement]; omega) (by rw [registers.1,decrement]; omega) auxiliary

/-- The closing branch's real149 state also receives its firmware from the
same environment, after its submitted ')' and stack/code frame are derived. -/
theorem print_firmware_close_supply (environment : PrintFirmwareEnvironment)
    {before : State} {world : BiosWorld} (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (auxiliary : Bool) :
    Nonempty (TeletypeFirmwareWitness (putCharRequestState (printListClosePrefix auxiliary before)) world) := by
  have actual := print_list_close_prefix_execution code entry auxiliary world
  have post := actual.2.2
  exact environment.teletype (printListClosePrefix auxiliary before) world post.code post.entry
    ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
    (by rw [post.registers .sp (by decide)]; exact lower)
    (by rw [post.registers .sp (by decide)]; exact upper)

/-- Counted right-parenthesis execution retaining the actual teletype firmware
witness.  The fixed nine instructions are MOV145/XOR147, the PutChar wrapper
and RET; `video.firmwareCount` is the same witness used by the execution. -/
theorem print_firmware_close_execution_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (auxiliary : Bool) :
    ∃ (video : TeletypeFirmwareWitness
          (putCharRequestState (printListClosePrefix auxiliary before)) world)
        (out : State) (after : BiosWorld),
      ArchitectureCore.Steps (video.firmwareCount+9) before out ∧
      BiosExecution (video.firmwareCount+9) before out world after
        ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) ∧
      PrintListClosePost context before out world after := by
  obtain ⟨video⟩ := print_firmware_close_supply environment (world := world)
    code entry cs ss lower upper auxiliary
  obtain ⟨out,after,cpu,bios,post⟩ := print_list_close_execution (world := world)
    code entry cs ss lower upper rep auxiliary video
  exact ⟨video,out,after,cpu,bios,post⟩

/-- Backward-compatible existential interface obtained by erasing the closing
firmware certificate. -/
theorem print_firmware_close_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (auxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) ∧
      PrintListClosePost context before out world after := by
  obtain ⟨video,out,after,cpu,bios,post⟩ :=
    print_firmware_close_execution_counted environment (world := world)
      code entry cs ss lower upper rep auxiliary
  exact ⟨video.firmwareCount+9,out,after,cpu,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_firmware_character
#print axioms SectorLisp.X86.print_firmware_name_supply
#print axioms SectorLisp.X86.print_firmware_close_supply
#print axioms SectorLisp.X86.print_firmware_close_execution_counted
#print axioms SectorLisp.X86.print_firmware_close_execution
