import SectorLisp.AssemblyPrintAtomBudget
import SectorLisp.X86.PrintListCallerFrame
import SectorLisp.X86.PrintTailRegisterBridge
import SectorLisp.X86.PrintDottedTail

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def dottedListRequests (context : PrintContext) (marker : Byte) (headRequests : List TeletypeRequest)
    (name : List Byte) : List TeletypeRequest :=
  characterRequests context marker++headRequests++dottedTailRequests context name

/-- A non-NIL saved atom selects actual140, and the finite name/closing
routine executes from independent firmware and represented name resources.
The head run/post is supplied by semantic induction; no dotted-tail child
machine run or successful printer endpoint is an added premise. -/
theorem print_list_dotted_completion_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve offset : Nat} {headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {name : List Byte} {origin middle : State} {world between : BiosWorld} {headCount : Nat}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (headRun : BiosExecution headCount origin middle world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype))
    (head : PrintListHeadPost context headReserve headRegisters headRequests
      (encodePtr (.atom offset)) origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (lookup : names offset=some name) (nonNil : offset ≠ 0)
    (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (tailAuxiliary firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary : Bool) :
    ∃ (characterFirmware : PrintCharacterFirmware
          (printAtomCall (printDottedCall
            (printListTailState tailAuxiliary middle (.atom offset)))) between)
        (characterOut : State) (characterAfter : BiosWorld) (nameCount : Nat)
        (nameOut : State) (nameAfter : BiosWorld)
        (closeFirmware : TeletypeFirmwareWitness
          (putCharRequestState (printListClosePrefix closeAuxiliary nameOut)) nameAfter)
        (out : State) (after : BiosWorld),
      PrintNameCountedCertificate context byteAuxiliary name
        (printPointerDispatch pointerAuxiliary characterOut) nameOut characterAfter nameAfter nameCount ∧
      ArchitectureCore.Steps
        ((headCount+5)+((2+(1+characterFirmware.count)+(2+nameCount))+
          (closeFirmware.firmwareCount+9))) origin out ∧
      BiosExecution
        ((headCount+5)+((2+(1+characterFirmware.count)+(2+nameCount))+
          (closeFirmware.firmwareCount+9))) origin out world after
        ((dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype) ∧
      PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
        (dottedListRequests context (readByteReg origin .al) headRequests name) origin out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next := by
  have originalName := resources.symbols offset name lookup
  have tailBound : PtrInHeap semantic.data.next (.atom offset) := by
    have bound := originalName.1.bound
    change offset<32768
    omega
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum budget tailAuxiliary
  have dottedResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have dottedStack := dispatch.2.2.2.2.2.1
  have dottedEntry : (printListTailState tailAuxiliary middle (.atom offset)).ip=140 := by
    simpa only [printListTailTarget,if_neg nonNil] using dispatch.2.2.2.2.1
  have dottedName := dottedResources.symbols offset name lookup
  have dottedLower : 522≤((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat := by
    have lower := dottedResources.lower
    omega
  have separate : offset+name.length<((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat-10 := by
    have extent := dottedName.2
    omega
  obtain ⟨characterFirmware,characterOut,characterAfter,nameCount,nameOut,nameAfter,
      closeFirmware,out,after,nameCertificate,dottedCpu,dottedBios,dotted,outHeap⟩ :=
    print_dotted_tail_execution_counted environment (world := between)
      dottedResources.heap dottedResources.code dottedEntry
      dottedResources.cs dottedResources.ss dottedResources.direction dottedLower dottedResources.upper
      dottedResources.context dottedName.1 dispatch.2.2.2.2.2.2 separate
      firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary
  have prefixRun : BiosExecution (headCount+5) origin (printListTailState tailAuxiliary middle (.atom offset)) world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,List.append_nil] using bios_execution_append headRun dispatch.2.1
  have run : BiosExecution
      ((headCount+5)+((2+(1+characterFirmware.count)+(2+nameCount))+
        (closeFirmware.firmwareCount+9))) origin out world after
      ((dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype) := by
    simpa only [dottedListRequests,List.map_append,List.append_assoc] using bios_execution_append prefixRun dottedBios
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have dottedProtected : PrintDottedBootProtected (printListTailState tailAuxiliary middle (.atom offset)) point := by
      unfold PrintDottedBootProtected
      rw [dottedStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (dotted.bytes point dottedProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have pair : printRegistersOf out=dottedTailRegisters name headRegisters := by
    rw [dotted.pair]
    unfold dottedTailRegisters
    rw [print_tail_put_character tailPost (BitVec.ofNat 8 249),head.pair]
  have post : PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context (readByteReg origin .al) headRequests name) origin out world after :=
    ⟨dotted.returned.trans (print_list_tail_caller_word head tailPost dottedStack resources.ss resources.upper),
      by rw [dotted.stack,dottedStack],pair,dotted.context,dotted.code,
      dotted.segments.trans (tailPost.segments.trans head.segments),
      dotted.direction.trans (tailPost.direction.trans head.direction),
      dotted.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      dotted.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp => (dotted.registers reg notAx notDx notSi notSp).trans
        ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,dotted.queue.trans head.queue,
      by simpa only [dottedListRequests,head.teletype,List.append_assoc] using dotted.teletype⟩
  exact ⟨characterFirmware,characterOut,characterAfter,nameCount,nameOut,nameAfter,
    closeFirmware,out,after,nameCertificate,bios_execution_steps run,run,post,outHeap⟩

/-- Backward-compatible dotted completion interface obtained by erasing its
separator, name and closing firmware/count certificates. -/
theorem print_list_dotted_completion (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve offset : Nat} {headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {name : List Byte} {origin middle : State} {world between : BiosWorld} {headCount : Nat}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (headRun : BiosExecution headCount origin middle world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype))
    (head : PrintListHeadPost context headReserve headRegisters headRequests
      (encodePtr (.atom offset)) origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (lookup : names offset=some name) (nonNil : offset ≠ 0)
    (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (tailAuxiliary firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count origin out ∧
      BiosExecution count origin out world after
        ((dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype) ∧
      PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
        (dottedListRequests context (readByteReg origin .al) headRequests name) origin out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next := by
  obtain ⟨characterFirmware,characterOut,characterAfter,nameCount,nameOut,nameAfter,
      closeFirmware,out,after,nameCertificate,cpu,bios,post,heap⟩ :=
    print_list_dotted_completion_counted environment resources headRun head headHeap lookup nonNil
      headMinimum budget tailAuxiliary firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary
  exact ⟨(headCount+5)+((2+(1+characterFirmware.count)+(2+nameCount))+
    (closeFirmware.firmwareCount+9)),out,after,cpu,bios,post,heap⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_dotted_completion_counted
#print axioms SectorLisp.X86.print_list_dotted_completion
