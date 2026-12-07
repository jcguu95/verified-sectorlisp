import SectorLisp.X86.PrintBuiltinObservedEntry
import SectorLisp.X86.PrintArgumentsObserved
import SectorLisp.X86.ApplyPrintBios
import SectorLisp.X86.BiosExecutionFirstStop

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The event-free eight-step entry transports the ENTIRE printer return
frame to the original Apply caller, including exchanged DI and protected
bytes. The intermediate caller word and footprint follow from its actual
SP/memory/segment equalities; no desired original return is assumed. -/
theorem print_builtin_arguments_return {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {reserve : Nat} {first : Ptr} {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before middle out : State} {world after : BiosWorld}
    (entry : PrintBuiltinEntryPost semantic before middle first)
    (run : PrintArgumentsReturnPost context reserve registers requests middle out world after) :
    PrintArgumentsReturnPost context reserve registers requests before out world after := by
  have stack := entry.registers .sp (by decide)
  have caller : loadWord middle .ss (middle.regs .sp)=loadWord before .ss (before.regs .sp) := by
    unfold loadWord
    rw [stack,entry.segments,entry.memory]
  refine ⟨run.returned.trans caller,by rw [run.stack,stack],run.pair,
    run.marker.trans (entry.registers .si (by decide)),run.context,run.code,
    run.segments.trans entry.segments,run.direction.trans entry.direction,
    run.interrupt.trans entry.interrupt,run.trap.trans entry.trap,
    (fun reg notAx notDx notSi notDi notSp => (run.registers reg notAx notDx notSi notDi notSp).trans
      (entry.registers reg notDi)),?_,run.queue,run.teletype⟩
  intro point protection
  have middleProtected : PrintBootProtected reserve middle point := by
    unfold PrintBootProtected
    rw [stack]
    exact protection
  exact (run.bytes point middleProtected).trans (congrFun entry.memory point)

private theorem apply_print_observed_world {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {reserve : Nat} {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before out : State} {after : BiosWorld}
    (post : PrintArgumentsReturnPost context reserve registers requests before out semantic.world after) :
    after=(printedState semantic requests).world := by
  have queue := post.queue
  have teletype := post.teletype
  cases after with
  | mk keys output =>
    change keys=semantic.world.keys at queue
    change output=semantic.world.teletype++requests at teletype
    change BiosWorld.mk keys output=BiosWorld.mk semantic.world.keys (semantic.world.teletype++requests)
    rw [queue,teletype]

/-- ONE actual Apply334 first-return trace derives the real eight-step159
entry and executes the same argument-printer remainder under derived concrete
resources. Every complete original printer/Apply frame, raw result and exact
world/events follow; no recursive machine IH, child success or AF/count is an
input. The semantic result word/bound come from the finite PRINT meaning. -/
theorem apply_print_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first rest callerEnvironment result : Ptr} {outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve count : Nat} {before out : State}
    {after : BiosWorld} {events : List BiosEvent}
    (meaning : PrintArgumentsBudget context semantic names arguments first
      ⟨BitVec.ofNat 16 28,encodePtr callerEnvironment⟩ outRegisters requests reserve)
    (rep : EvalMemoryRep semantic before) (resources : PrintMachineResources context semantic names reserve before)
    (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.data.next arguments)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (resultWord : outRegisters.ax=encodePtr result) (resultBound : PtrInHeap semantic.data.next result)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out semantic.world after events) :
    PrintArgumentsReturnPost context reserve outRegisters requests before out semantic.world after ∧
    ApplyProcedurePost semantic (printedState semantic requests) before out result ∧
    events=requests.map BiosEvent.teletype ∧ after=(printedState semantic requests).world ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out semantic.world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,remaining,cost,tail,entryPost,prefixCpu,prefixBios⟩ :=
    apply_print_bounded_until_entry rep cell operatorWord argumentsWord resources.code entry (Nat.le_refl _) excluded observed
  have prepared := print_builtin_entry_resources resources entryPost
  have marker : (printBuiltinEntry auxiliary before).regs .si=encodePtr arguments :=
    (entryPost.registers .si (by decide)).trans argumentsWord
  have pair : printRegistersOf (printBuiltinEntry auxiliary before)=
      PrintRegisters.mk (BitVec.ofNat 16 28) (encodePtr callerEnvironment) := by
    unfold printRegistersOf
    rw [entryPost.registers .ax (by decide),entryPost.registers .dx (by decide),operatorWord,environmentWord]
    exact congrArg (fun ax => PrintRegisters.mk ax (encodePtr callerEnvironment)) (by decide)
  have printerObserved : BiosExecutionUntil
      (fun current => ((printBuiltinEntry auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printBuiltinEntry auxiliary before) out semantic.world after events := by
    simpa only [entryPost.registers .sp (by decide)] using tail
  obtain ⟨printerPost,eventSound,heap,printerCpu,printerBios⟩ :=
    print_arguments_machine_observed environment meaning (printBuiltinEntry auxiliary before) semantic.world prepared
      entryPost.entry marker entryPost.firstWord argumentsBound entryPost.firstBound pair
      remaining out after events printerObserved
  have post := print_builtin_arguments_return entryPost printerPost
  have complete := print_arguments_apply_post rep post resources.ss resources.upper fields resultWord resultBound
  exact ⟨post,complete,eventSound,apply_print_observed_world post,bios_until_steps observed,bios_until_raw observed⟩

/-- Finite independent supply yields an actual full Apply PRINT run; its
first return and EVERY actual first return satisfy the complete original
printer/Apply caller frames, ordered events and precise semantic world.
The two firmware obligations are distinct and no completion is assumed. -/
theorem apply_print_first_return_refines (environment : PrintObservedFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first rest callerEnvironment result : Ptr} {outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat} {before : State}
    (meaning : PrintArgumentsBudget context semantic names arguments first
      ⟨BitVec.ofNat 16 28,encodePtr callerEnvironment⟩ outRegisters requests reserve)
    (rep : EvalMemoryRep semantic before) (resources : PrintMachineResources context semantic names reserve before)
    (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.data.next arguments)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (resultWord : outRegisters.ax=encodePtr result) (resultBound : PtrInHeap semantic.data.next result) :
    ∃ count out after,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out semantic.world after (requests.map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters requests before out semantic.world after ∧
      ApplyProcedurePost semantic (printedState semantic requests) before out result ∧
      after=(printedState semantic requests).world ∧ ArchitectureCore.Steps count before out ∧
      BiosExecution count before out semantic.world after (requests.map BiosEvent.teletype) ∧
      (∀ actualCount actual next events,
        BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          actualCount before actual semantic.world next events →
        PrintArgumentsReturnPost context reserve outRegisters requests before actual semantic.world next ∧
        ApplyProcedurePost semantic (printedState semantic requests) before actual result ∧
        events=requests.map BiosEvent.teletype ∧ next=(printedState semantic requests).world ∧
        ArchitectureCore.Steps actualCount before actual ∧ BiosExecution actualCount before actual semantic.world next events) := by
  obtain ⟨fullCount,fullOut,fullAfter,fullBios,fullPost,fullQueue,fullOutput⟩ :=
    apply_print_bios environment.supply meaning rep resources cell argumentsBound operatorWord argumentsWord
      environmentWord entry fields resultWord resultBound false
  have crossed : (before.regs .sp).toNat<(fullOut.regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have upper := resources.upper
    omega
  obtain ⟨count,out,after,events,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat < (current.regs .sp).toNat) fullBios crossed
  obtain ⟨post,complete,eventSound,worldEq,cpu,bios⟩ :=
    apply_print_observed_first_return environment.preservation meaning rep resources cell argumentsBound
      operatorWord argumentsWord environmentWord entry fields resultWord resultBound first
  have firstSound := first
  rw [eventSound] at firstSound
  have biosSound := bios
  rw [eventSound] at biosSound
  refine ⟨count,out,after,firstSound,post,complete,worldEq,cpu,biosSound,?_⟩
  intro actualCount actual next events observed
  exact apply_print_observed_first_return environment.preservation meaning rep resources cell argumentsBound
    operatorWord argumentsWord environmentWord entry fields resultWord resultBound observed

end SectorLisp.X86

#print axioms SectorLisp.X86.print_builtin_arguments_return
#print axioms SectorLisp.X86.apply_print_observed_first_return
#print axioms SectorLisp.X86.apply_print_first_return_refines
