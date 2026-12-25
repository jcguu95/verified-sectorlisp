import SectorLisp.AssemblyConcretePrimitiveStack
import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.ApplyPrintBios

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- A concrete PRINT stack certificate selects the actual finite printer
reserve. Any larger allowance suffices for the real eight-instruction prefix,
full printer and Apply return, while preserving the complete carried table.
The full inclusive spare suffix is also retained; its common limit lies
below all stack writes. The independent BIOS ABI remains explicit. -/
theorem apply_runtime_print_spare_bios (firmware : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic output : RuntimeEvalState} {before : State} {limit : Nat}
    {arguments first rest callerEnvironment result : Ptr} {events : List BiosEvent}
    {reserve allowance : Nat}
    (certificate : PrintEffectStack context semantic arguments first callerEnvironment output result events reserve)
    (fits : reserve≤allowance)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.eval.data.next arguments)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false) (bx : before.regs .bx=2)
    (contextRep : PrintContextRep context before)
    (lower : 512+allowance≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (limitFloor : limit<(before.regs .sp).toNat-allowance)
    (fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-allowance)
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334) :
    ∃ count out, BiosExecution count before out semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit := by
  have ordered := rep.spare.ordered
  cases certificate with
  | @realized registers requests result reserve budget resultWord resultBound =>
    have actualLower : 512+reserve≤(before.regs .sp).toNat := by omega
    have actualSeparate : semantic.finish<(before.regs .sp).toNat-reserve := by omega
    have actualFields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<(before.regs .sp).toNat-reserve := by
      intro symbol car cdr defined
      have bound := fields symbol car cdr defined
      omega
    have resources := runtime_rep_print_resources rep.runtime code cs ss direction bx contextRep
      actualLower upper (Nat.le_of_lt actualSeparate)
    have entryTrace := apply_print_entry_bios rep.runtime.evaluation cell operatorWord argumentsWord code entry false semantic.eval.world
    have entryRep := runtime_spare_readonly_rep rep entryTrace.2.representation entryTrace.2.memory entryTrace.2.segments
    have prepared := print_builtin_entry_resources resources entryTrace.2
    have marker : (printBuiltinEntry false before).regs .si=encodePtr arguments :=
      (entryTrace.2.registers .si (by decide)).trans argumentsWord
    have pair : printRegistersOf (printBuiltinEntry false before)=
        PrintRegisters.mk (BitVec.ofNat 16 28) (encodePtr callerEnvironment) := by
      unfold printRegistersOf
      rw [entryTrace.2.registers .ax (by decide),entryTrace.2.registers .dx (by decide),operatorWord,environmentWord]
      exact congrArg (fun ax => PrintRegisters.mk ax (encodePtr callerEnvironment)) (by decide)
    obtain ⟨count,out,after,cpu,bios,post,heap⟩ := print_arguments_machine_forward firmware budget prepared
      entryTrace.2.entry marker entryTrace.2.firstWord argumentsBound entryTrace.2.firstBound pair false
    have entryFields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<((printBuiltinEntry false before).regs .sp).toNat-reserve := by
      intro symbol car cdr defined
      rw [entryTrace.2.registers .sp (by decide)]
      exact actualFields symbol car cdr defined
    have entrySeparate : semantic.finish<((printBuiltinEntry false before).regs .sp).toNat-reserve := by
      rw [entryTrace.2.registers .sp (by decide)]
      exact actualSeparate
    have entryLimit : limit<((printBuiltinEntry false before).regs .sp).toNat-reserve := by
      rw [entryTrace.2.registers .sp (by decide)]
      omega
    have represented := runtime_print_spare_rep entryRep post prepared.upper entryFields entryLimit
    have callee := print_arguments_apply_post entryTrace.2.representation post prepared.ss prepared.upper
      entryFields resultWord resultBound
    have complete := apply_tail_apply_post_compose (print_builtin_entry_tail_frame entryTrace.2) callee upper
    have run : BiosExecution (8+count) before out semantic.eval.world after (requests.map BiosEvent.teletype) := by
      simpa only [List.nil_append] using bios_execution_append entryTrace.1 bios
    have worldEq : after=(printedState semantic.eval requests).world := by
      have queue := post.queue
      have teletype := post.teletype
      cases after with
      | mk keys output =>
        change keys=semantic.eval.world.keys at queue
        change output=semantic.eval.world.teletype++requests at teletype
        change BiosWorld.mk keys output=BiosWorld.mk semantic.eval.world.keys (semantic.eval.world.teletype++requests)
        rw [queue,teletype]
    rw [worldEq] at run
    exact ⟨8+count,out,run,complete,represented⟩

/-- The exact max16 policy allowance used by the concrete Apply PRINT rule
discharges the certified printer budget, with the full carried table frame. -/
theorem apply_runtime_print_spare_fits_bios (firmware : PrintFirmwareEnvironment)
    {policy : StackPolicy} {context : PrintContext} {semantic output : RuntimeEvalState} {before : State} {limit : Nat}
    {arguments first rest callerEnvironment result : Ptr} {events : List BiosEvent}
    (fits : PrintStackFits policy context semantic arguments first callerEnvironment output result events)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (argumentsBound : PtrInHeap semantic.eval.data.next arguments)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false) (bx : before.regs .bx=2)
    (contextRep : PrintContextRep context before)
    (lower : 512+max 16 (policy.printReserve semantic arguments)≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768)
    (limitFloor : limit<(before.regs .sp).toNat-max 16 (policy.printReserve semantic arguments))
    (fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-max 16 (policy.printReserve semantic arguments))
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334) :
    ∃ count out, BiosExecution count before out semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit := by
  obtain ⟨reserve,certificate,bounded⟩ := fits
  exact apply_runtime_print_spare_bios firmware certificate
    (Nat.le_trans bounded (Nat.le_max_right _ _)) cell argumentsBound rep code
    cs ss direction bx contextRep lower upper limitFloor fields operatorWord argumentsWord environmentWord entry

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_runtime_print_spare_bios
#print axioms SectorLisp.X86.apply_runtime_print_spare_fits_bios
