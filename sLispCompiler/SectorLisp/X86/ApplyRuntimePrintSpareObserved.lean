import SectorLisp.X86.ApplyRuntimePrintSpareBios
import SectorLisp.X86.ApplyPrintObserved

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual Apply334 PRINT first return satisfies the concrete stack
certificate's exact effect, original Apply caller and full runtime/name-table
representation and every inclusive spare byte through the common limit. The original complete printer byte frame is also exposed for
subsequent spare-memory transport. The certificate contains finite semantics,
not a successful machine output or any recursive machine IH. -/
theorem apply_runtime_print_spare_observed_first_return (firmware : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic output : RuntimeEvalState} {before out : State} {limit : Nat}
    {arguments first rest callerEnvironment result : Ptr} {events actualEvents : List BiosEvent}
    {reserve allowance count : Nat} {after : BiosWorld}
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
    (environmentWord : before.regs .dx=encodePtr callerEnvironment) (entry : before.ip=334)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out semantic.eval.world after actualEvents) :
    ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
    actualEvents=events ∧ after=output.eval.world ∧ ArchitectureCore.Steps count before out ∧
    BiosExecution count before out semantic.eval.world after actualEvents ∧
    (∃ registers requests, events=requests.map BiosEvent.teletype ∧
      PrintArgumentsReturnPost context reserve registers requests before out semantic.eval.world after) := by
  have ordered := rep.spare.ordered
  cases certificate with
  | @realized registers requests result reserve budget resultWord resultBound =>
    have actualLower : 512+reserve≤(before.regs .sp).toNat := by omega
    have actualSeparate : semantic.finish<(before.regs .sp).toNat-reserve := by omega
    have actualFloor : limit<(before.regs .sp).toNat-reserve := by omega
    have actualFields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<(before.regs .sp).toNat-reserve := by
      intro symbol car cdr defined
      have bound := fields symbol car cdr defined
      omega
    have resources := runtime_rep_print_resources rep.runtime code cs ss direction bx contextRep actualLower upper
      (Nat.le_of_lt actualSeparate)
    obtain ⟨post,complete,eventSound,worldEq,cpu,bios⟩ :=
      apply_print_observed_first_return firmware budget rep.runtime.evaluation resources cell argumentsBound operatorWord
        argumentsWord environmentWord entry actualFields resultWord resultBound observed
    have represented := runtime_print_spare_rep rep post upper actualFields actualFloor
    exact ⟨complete,represented,eventSound,worldEq,cpu,bios,registers,requests,rfl,post⟩

/-- Independent finite BIOS supply realizes the concrete PRINT certificate;
its extracted first return and EVERY actual first return meet the full runtime/spare
and original Apply caller contracts. Semantic world/events are derived, and
all observed returns retain the complete printer frame for later composition. -/
theorem apply_runtime_print_spare_first_return_refines (firmware : PrintObservedFirmwareEnvironment)
    {context : PrintContext} {semantic output : RuntimeEvalState} {before : State} {limit : Nat}
    {arguments first rest callerEnvironment result : Ptr} {events : List BiosEvent} {reserve allowance : Nat}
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
    ∃ count out,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out semantic.eval.world output.eval.world events ∧
      (∀ actualCount actual next actualEvents,
        BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          actualCount before actual semantic.eval.world next actualEvents →
        ApplyProcedurePost semantic.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
        actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps actualCount before actual ∧
        BiosExecution actualCount before actual semantic.eval.world next actualEvents ∧
        (∃ registers requests, events=requests.map BiosEvent.teletype ∧
          PrintArgumentsReturnPost context reserve registers requests before actual semantic.eval.world next)) := by
  obtain ⟨fullCount,fullOut,fullBios,fullPost,fullRep⟩ :=
    apply_runtime_print_spare_bios firmware.supply certificate fits cell argumentsBound rep code cs ss direction bx
      contextRep lower upper limitFloor fields operatorWord argumentsWord environmentWord entry
  have crossed : (before.regs .sp).toNat<(fullOut.regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat<((before.regs .sp).toNat+2)%65536
    omega
  obtain ⟨count,out,after,actualEvents,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) fullBios crossed
  obtain ⟨post,represented,eventSound,worldEq,cpu,bios,frame⟩ :=
    apply_runtime_print_spare_observed_first_return firmware.preservation certificate fits cell argumentsBound rep code
      cs ss direction bx contextRep lower upper limitFloor fields operatorWord argumentsWord environmentWord entry first
  have firstSound := first
  rw [eventSound,worldEq] at firstSound
  have biosSound := bios
  rw [eventSound,worldEq] at biosSound
  refine ⟨count,out,firstSound,post,represented,cpu,biosSound,?_⟩
  intro actualCount actual next actualEvents observed
  exact apply_runtime_print_spare_observed_first_return firmware.preservation certificate fits cell argumentsBound rep code
    cs ss direction bx contextRep lower upper limitFloor fields operatorWord argumentsWord environmentWord entry observed

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_runtime_print_spare_observed_first_return
#print axioms SectorLisp.X86.apply_runtime_print_spare_first_return_refines
