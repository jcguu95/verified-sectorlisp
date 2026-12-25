import SectorLisp.X86.PrintBuiltinEntryBios
import SectorLisp.X86.PrintArgumentsEvalMemory

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The actual eight-step entry has the same caller stack and heap as the
original Apply334 state, allowing its genuine PRINT return to compose. -/
theorem print_builtin_entry_tail_frame {semantic : AssemblyLisp.EvalState}
    {before out : State} {first : Ptr} (post : PrintBuiltinEntryPost semantic before out first) :
    ApplyTailFrame semantic semantic before out := by
  refine ⟨post.representation,post.code,post.registers .sp (by decide),post.registers .bx (by decide),
    post.segments,post.direction,post.interrupt,post.trap,?_,Nat.le_refl _,?_⟩
  · intro offset above bound
    unfold loadWord
    rw [post.memory,post.segments]
  · intro address old
    rfl

/-- Complete actual Apply334 PRINT execution for any finite argument
printer derivation and its stack annotation. Firmware, initial heap/atomic
representation and byte extents are independent conditions; no completed
machine child or primitive result is assumed. -/
theorem apply_print_bios (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first rest callerEnvironment result : Ptr} {outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat} {before : State}
    (meaning : PrintArgumentsBudget context semantic names arguments first
      ⟨BitVec.ofNat 16 28,encodePtr callerEnvironment⟩ outRegisters requests reserve)
    (rep : EvalMemoryRep semantic before)
    (resources : PrintMachineResources context semantic names reserve before)
    (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.data.next arguments)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment)
    (entry : before.ip=334)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (resultWord : outRegisters.ax=encodePtr result) (resultBound : PtrInHeap semantic.data.next result)
    (auxiliary : Bool) :
    ∃ count out after,
      BiosExecution count before out semantic.world after (requests.map BiosEvent.teletype) ∧
      ApplyProcedurePost semantic (printedState semantic requests) before out result ∧
      after.keys=semantic.world.keys ∧ after.teletype=(printedState semantic requests).world.teletype := by
  have entryTrace := apply_print_entry_bios rep cell operatorWord argumentsWord resources.code entry auxiliary semantic.world
  have prepared := print_builtin_entry_resources resources entryTrace.2
  have marker : (printBuiltinEntry auxiliary before).regs .si=encodePtr arguments :=
    (entryTrace.2.registers .si (by decide)).trans argumentsWord
  have pair : printRegistersOf (printBuiltinEntry auxiliary before)=
      PrintRegisters.mk (BitVec.ofNat 16 28) (encodePtr callerEnvironment) := by
    unfold printRegistersOf
    rw [entryTrace.2.registers .ax (by decide),entryTrace.2.registers .dx (by decide),operatorWord,environmentWord]
    exact congrArg (fun ax => PrintRegisters.mk ax (encodePtr callerEnvironment)) (by decide)
  obtain ⟨count,out,after,cpu,bios,post,heap⟩ := print_arguments_machine_forward environment meaning prepared
    entryTrace.2.entry marker entryTrace.2.firstWord argumentsBound entryTrace.2.firstBound pair auxiliary
  have entryFields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<((printBuiltinEntry auxiliary before).regs .sp).toNat-reserve := by
    intro symbol car cdr defined
    rw [entryTrace.2.registers .sp (by decide)]
    exact fields symbol car cdr defined
  have callee := print_arguments_apply_post entryTrace.2.representation post prepared.ss prepared.upper
    entryFields resultWord resultBound
  have complete := apply_tail_apply_post_compose (print_builtin_entry_tail_frame entryTrace.2) callee resources.upper
  have run : BiosExecution (8+count) before out semantic.world after (requests.map BiosEvent.teletype) := by
    simpa only [List.nil_append] using bios_execution_append entryTrace.1 bios
  exact ⟨8+count,out,after,run,complete,post.queue,post.teletype⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_builtin_entry_tail_frame
#print axioms SectorLisp.X86.apply_print_bios
