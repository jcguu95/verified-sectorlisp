import SectorLisp.Intel8086.FetchInstructionExecution

namespace SectorLisp.Intel8086
namespace OrdinaryActionNextIP

/-- Universal correspondence in the ACTUAL completed data layer: a nonflush
Action has sequential nextIP. CALL/RET/JMP/IRET are excluded by their real typed
family action tags; untaken Jcc/LOOP use actual pre-state flags/CX. No expected
post-IP, action result or future response is a premise. This theorem covers
this model's completed ordinary Action, not REP/WAIT/exception/entry phases. -/
theorem nonflush_action_next_IP {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment} {length : Nat}
    {instruction : Instruction} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (actual : ExecutionData.Action platform profiles selected length instruction before world beats after finalWorld)
    (nonflush : Retirement.needsQueueReset instruction before = false) :
    after.ip = ControlFlow.nextIP before length := by
  refine ExecutionData.Action.rec
    (motive := fun instruction before _ _ after _ _ =>
      Retirement.needsQueueReset instruction before = false →
      after.ip = ControlFlow.nextIP before length)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ actual nonflush
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro source before after world finalWorld beats data nonflush
    rfl
  · intro destination before after world finalWorld beats data nonflush
    rfl
  · intro source before after world finalWorld beats data nonflush
    rfl
  · intro destination before after world finalWorld beats data nonflush
    rfl
  · intro instruction before after world finalWorld beats data nonflush
    cases data <;> simp_all [Retirement.needsQueueReset]
  · intro instruction before after world finalWorld beats data nonflush
    cases data <;> simp_all [Retirement.needsQueueReset]
  · intro instruction before after world finalWorld beats data nonflush
    cases data <;> simp_all [Retirement.needsQueueReset]
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro operation before after world finalWorld beats data nonflush
    rfl
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro instruction before after world finalWorld beats data nonflush
    rfl
  · intro before after world finalWorld beats data nonflush
    simp [Retirement.needsQueueReset] at nonflush
  · intro operation width before after world finalWorld beats data nonflush
    rfl
  · intro condition displacement before world nonflush
    simp_all [Retirement.needsQueueReset, ControlFlow.conditionalData, ControlFlow.branchTaken,
      SectorLisp.X86.setIp]
  · intro condition displacement before world nonflush
    simp_all [Retirement.needsQueueReset, ControlFlow.loopData, SectorLisp.X86.setIp]
  · intro vector before world nonflush
    rfl
  · intro before world nonflush
    rfl
  · intro before world nonflush
    rfl

theorem actual_MOV_next_IP {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment} {length : Nat}
    {width : Width} {destination : Operand width} {source : Source width}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (actual : ExecutionData.Action platform profiles selected length (.mov width destination source)
      before world beats after finalWorld) : after.ip = ControlFlow.nextIP before length :=
  nonflush_action_next_IP actual rfl

theorem actual_ALU_next_IP {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment} {length : Nat}
    {operation : AluOperation} {width : Width} {destination : Operand width} {source : Source width}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (actual : ExecutionData.Action platform profiles selected length (.alu operation width destination source)
      before world beats after finalWorld) : after.ip = ControlFlow.nextIP before length :=
  nonflush_action_next_IP actual rfl

theorem actual_TEST_next_IP {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment} {length : Nat}
    {width : Width} {left : Operand width} {right : Source width}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (actual : ExecutionData.Action platform profiles selected length (.test width left right)
      before world beats after finalWorld) : after.ip = ControlFlow.nextIP before length :=
  nonflush_action_next_IP actual rfl

theorem actual_flag_next_IP {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment} {length : Nat} {operation : FlagOperation}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (actual : ExecutionData.Action platform profiles selected length (.flags operation)
      before world beats after finalWorld) : after.ip = ControlFlow.nextIP before length :=
  nonflush_action_next_IP actual rfl

/-- The actual parser theorem fixes LEN to consumed bytes, including prefixes.
This connects the real typed data Action to that count. The nonflush premise
is a computable condition on the decoded instruction and ACTUAL pre-state;
it does not assume any post-IP or successful external transaction. -/
theorem actual_decoded_nonflush_next_IP {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment}
    {original consumed : RequestObservation.State World}
    (parsed : FetchDecodeStream.Parsed platform original consumed)
    {after : ArchitecturalState} {finalWorld : World} {beats : List BusAccess.Beat}
    (actual : ExecutionData.Action platform profiles selected parsed.decoded.length parsed.decoded.instruction
      consumed.frame.bus.machine.arch consumed.frame.world beats after finalWorld)
    (nonflush : Retirement.needsQueueReset parsed.decoded.instruction consumed.frame.bus.machine.arch = false) :
    after.ip = consumed.frame.bus.machine.arch.ip + BitVec.ofNat 16 parsed.bytes.length := by
  have result := nonflush_action_next_IP actual nonflush
  simpa only [ControlFlow.nextIP, FetchDecodeStream.parsed_length_is_exact_consumed_count parsed] using result

/- OPEN: universal cursor-retirement composition with original/consumed regs,
flags and IP preservation; true branch/call/return target/manual correspondence;
REP/WAIT/error/entry/HLT global dispatch; physical clock/QS. Completion of this
lemma does not certify every ISA family or upgrade source-only/formal counts. -/
end OrdinaryActionNextIP
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.OrdinaryActionNextIP.nonflush_action_next_IP
#print axioms SectorLisp.Intel8086.OrdinaryActionNextIP.actual_MOV_next_IP
#print axioms SectorLisp.Intel8086.OrdinaryActionNextIP.actual_ALU_next_IP
#print axioms SectorLisp.Intel8086.OrdinaryActionNextIP.actual_TEST_next_IP
#print axioms SectorLisp.Intel8086.OrdinaryActionNextIP.actual_flag_next_IP
#print axioms SectorLisp.Intel8086.OrdinaryActionNextIP.actual_decoded_nonflush_next_IP
