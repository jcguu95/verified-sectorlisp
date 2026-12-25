import SectorLisp.X86.PrintMachineGoals
import SectorLisp.X86.PrintListHeadCompose
import SectorLisp.X86.PrintFirmwareEnvironment

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- A list-head run retaining both the actual separator firmware witness and
the recursively selected counted object run.  Its machine count is therefore
determined by this concrete `before/world` pair, rather than chosen outside
the firmware-dependent execution. -/
structure PrintHeadCountedCertificate (context : PrintContext)
    (semantic : AssemblyLisp.EvalState) (headReserve : Nat)
    (headRegisters : PrintRegisters) (headRequests : List TeletypeRequest)
    (tail : Ptr) (before : State) (world : BiosWorld) : Type where
  firmware : PrintCharacterFirmware (printAtomCall (printListHeadCall before)) world
  middle : State
  between : BiosWorld
  childCount : Nat
  out : State
  after : BiosWorld
  child : PrintObjectMachineRunCertificate context semantic headRegisters headRequests headReserve
    middle between childCount out after
  cpu : ArchitectureCore.Steps ((3+(1+firmware.count))+childCount) before out
  bios : BiosExecution ((3+(1+firmware.count))+childCount) before out world after
    ((characterRequests context (readByteReg before .al)++headRequests).map BiosEvent.teletype)
  post : PrintListHeadPost context headReserve headRegisters headRequests (encodePtr tail) before out world after
  heap : MachineHeap out semantic.data.heap semantic.data.next
  tailBound : PtrInHeap semantic.data.next tail

/-- Counted list-head execution.  Unlike the legacy interface below, the
recursive child certificate and the separator firmware witness are not
erased at the `PrintHeadExecution` boundary. -/
theorem print_head_execution_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car cdr : Ptr} {marker : Byte}
    {registers headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {before : State} {world : BiosWorld}
    (resources : PrintMachineResources context semantic names parentReserve before)
    (cell : semantic.data.heap address=some (car,cdr)) (entry : before.ip=124)
    (source : before.regs .si=encodeCell address) (readAl : readByteReg before .al=marker)
    (sameDx : before.regs .dx=registers.dx) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (headIH : PrintObjectMachineCountedGoal context semantic names car (putCharacter registers marker)
      headRegisters headRequests headReserve) (firmwareAuxiliary : Bool) :
    Nonempty (PrintHeadCountedCertificate context semantic headReserve headRegisters headRequests
      cdr before world) := by
  have lower : 524≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  have prelude := print_list_head_prelude_execution resources.heap cell resources.code entry
    resources.cs resources.ss (by omega) resources.upper source resources.bx world
  have headFrame := print_list_head_registers before
  have firstOffset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondOffset : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have callLower : 520≤((printListHeadCall before).regs .sp).toNat := by
    rw [headFrame.1,secondOffset,firstOffset]
    omega
  have callUpper : ((printListHeadCall before).regs .sp).toNat+1<32768 := by
    rw [headFrame.1,secondOffset,firstOffset]
    have upper := resources.upper
    omega
  have bx := headFrame.2.2.1 .bx (by decide) (by decide)
  have calledContext : PrintContextRep context (printListHeadCall before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  have supply := print_firmware_name_supply environment firmwareAuxiliary
  obtain ⟨firmware⟩ := supply.provide (printListHeadCall before) world prelude.2.2.1
    prelude.2.2.2.2.1 resources.cs resources.ss callLower callUpper
  obtain ⟨middle,between,prefixCpu,prefixBios,separator⟩ :=
    print_put_character_execution_counted (world := world) prelude.2.2.1 prelude.2.2.2.2.1
      resources.cs resources.ss callLower callUpper calledContext firmware
  have prepared := print_head_resources resources cell entry source headMinimum budget separator
  have pair : printRegistersOf middle=putCharacter registers marker := by
    rw [prepared.2.2.1,readAl]
    apply put_character_same_dx marker
    exact sameDx
  obtain ⟨childCount,out,after,child⟩ := headIH middle between prepared.1
    separator.entry prepared.2.1 prepared.2.2.2 pair
  have composed := print_list_head_execution_compose resources.heap cell resources.code entry resources.cs resources.ss
    lower resources.upper source resources.bx headMinimum prefixBios separator child.2.1 child.2.2.1
  exact ⟨⟨firmware,middle,between,childCount,out,after,child,
    composed.1,composed.2.1,composed.2.2.1,composed.2.2.2.1,
    (resources.heap.children address car cdr cell).2⟩⟩

/-- Actual list-head execution from original resources and the recursive
semantic object IH. All firmware, separator execution and child-entry resources
are derived here; only the object IH supplied by finite semantic induction
is used. The eventual mutual theorem discharges this local IH. -/
theorem print_head_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car cdr : Ptr} {marker : Byte}
    {registers headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {before : State} {world : BiosWorld}
    (resources : PrintMachineResources context semantic names parentReserve before)
    (cell : semantic.data.heap address=some (car,cdr)) (entry : before.ip=124)
    (source : before.regs .si=encodeCell address) (readAl : readByteReg before .al=marker)
    (sameDx : before.regs .dx=registers.dx) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (headIH : PrintObjectMachineGoal context semantic names car (putCharacter registers marker)
      headRegisters headRequests headReserve) (firmwareAuxiliary : Bool) :
    ∃ count out after,
      BiosExecution count before out world after
        ((characterRequests context (readByteReg before .al)++headRequests).map BiosEvent.teletype) ∧
      PrintListHeadPost context headReserve headRegisters headRequests (encodePtr cdr) before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next ∧ PtrInHeap semantic.data.next cdr := by
  have lower : 524≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  have prelude := print_list_head_prelude_execution resources.heap cell resources.code entry
    resources.cs resources.ss (by omega) resources.upper source resources.bx world
  have headFrame := print_list_head_registers before
  have firstOffset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondOffset : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have callLower : 520≤((printListHeadCall before).regs .sp).toNat := by
    rw [headFrame.1,secondOffset,firstOffset]
    omega
  have callUpper : ((printListHeadCall before).regs .sp).toNat+1<32768 := by
    rw [headFrame.1,secondOffset,firstOffset]
    have upper := resources.upper
    omega
  have bx := headFrame.2.2.1 .bx (by decide) (by decide)
  have calledContext : PrintContextRep context (printListHeadCall before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  have supply := print_firmware_name_supply environment firmwareAuxiliary
  obtain ⟨firmware⟩ := supply.provide (printListHeadCall before) world prelude.2.2.1
    prelude.2.2.2.2.1 resources.cs resources.ss callLower callUpper
  obtain ⟨prefixCount,middle,between,prefixCpu,prefixBios,separator⟩ :=
    print_put_character_execution (world := world) prelude.2.2.1 prelude.2.2.2.2.1
      resources.cs resources.ss callLower callUpper calledContext firmware
  have prepared := print_head_resources resources cell entry source headMinimum budget separator
  have pair : printRegistersOf middle=putCharacter registers marker := by
    rw [prepared.2.2.1,readAl]
    apply put_character_same_dx marker
    exact sameDx
  obtain ⟨childCount,out,after,childRun,childPost,childHeap⟩ := headIH middle between prepared.1
    separator.entry prepared.2.1 prepared.2.2.2 pair
  have composed := print_list_head_execution_compose resources.heap cell resources.code entry resources.cs resources.ss
    lower resources.upper source resources.bx headMinimum prefixBios separator childRun childPost
  exact ⟨(3+(1+prefixCount))+childCount,out,after,composed.2.1,composed.2.2.1,
    composed.2.2.2.1,(resources.heap.children address car cdr cell).2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_head_execution
#print axioms SectorLisp.X86.print_head_execution_counted
#print axioms SectorLisp.X86.PrintHeadCountedCertificate
