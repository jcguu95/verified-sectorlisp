import SectorLisp.X86.PrintArgumentsCrEntry

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- PRINT159 returns with DI equal to the original SI argument marker.
AX/DX are the semantic printer result, and SI follows object traversal. -/
structure PrintArgumentsReturnPost (printContext : PrintContext) (reserve : Nat)
    (outRegisters : PrintRegisters) (requests : List TeletypeRequest)
    (before out : State) (world after : BiosWorld) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  pair : printRegistersOf out=outRegisters
  marker : out.regs .di=before.regs .si
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .di → reg ≠ .sp →
    out.regs reg=before.regs reg
  bytes : ∀ point, PrintBootProtected reserve before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++requests

/-- Compose a completed character characterPost and a proved object return.
The characterPost preserves the caller word above SP and the entire object budget. -/
theorem print_character_object_return {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world between after : BiosWorld} (ss : before.segments .ss=0x7c0)
    (upper : (before.regs .sp).toNat+1<32768) (minimum : 8≤reserve)
    (characterPost : PrintPutCharacterPost context before middle world between)
    (object : PrintReturnPost context reserve registers requests middle out between after) :
    PrintReturnPost context reserve registers
      (characterRequests context (readByteReg before .al)++requests) before out world after := by
  have caller : loadWord middle .ss (middle.regs .sp)=loadWord before .ss (before.regs .sp) := by
    have point : (physical (before.segments .ss) (before.regs .sp)).toNat=
        31744+(before.regs .sp).toNat := by rw [ss,physical_boot_toNat]
    have next : (physical (before.segments .ss) (before.regs .sp)+1).toNat=
        31744+(before.regs .sp).toNat+1 := by
      rw [address_next_toNat (by rw [point]; omega),point]
    have first := characterPost.bytes (physical (before.segments .ss) (before.regs .sp))
      ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
    have second := characterPost.bytes (physical (before.segments .ss) (before.regs .sp)+1)
      ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
    unfold loadWord read16
    rw [characterPost.stack,characterPost.segments,first,second]
  refine ⟨object.returned.trans caller,by rw [object.stack,characterPost.stack],object.pair,
    object.context,object.code,object.segments.trans characterPost.segments,
    object.direction.trans characterPost.direction,object.interrupt.trans characterPost.interrupt,
    object.trap.trans characterPost.trap,
    (fun reg notAx notDx notSi notSp => (object.registers reg notAx notDx notSi notSp).trans
      (characterPost.registers reg notAx notDx notSp)),?_,object.queue.trans characterPost.queue,?_⟩
  · intro point protection
    have middleProtected : PrintBootProtected reserve middle point := by
      unfold PrintBootProtected
      rw [characterPost.stack]
      exact protection
    have prefixProtected : PrintNameBootProtected before point := by
      rcases protection with ⟨boot,bound,left | right⟩
      · exact ⟨boot,bound,Or.inl (by omega)⟩
      · exact ⟨boot,bound,Or.inr right⟩
    exact (object.bytes point middleProtected).trans (characterPost.bytes point prefixProtected)
  · rw [object.teletype,characterPost.teletype,List.append_assoc]

/-- Lift the real CR-call return across XCHG/TEST/JNE/MOV entry. The exact
new DI is retained instead of asserting preservation of the old DI. -/
theorem print_arguments_cr_return {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world after : BiosWorld} (entry : PrintArgumentsCrEntryPost before middle)
    (run : PrintReturnPost context reserve registers requests middle out world after) :
    PrintArgumentsReturnPost context reserve registers requests before out world after := by
  have stack := entry.registers .sp (by decide) (by decide) (by decide)
  have caller : loadWord middle .ss (middle.regs .sp)=loadWord before .ss (before.regs .sp) := by
    unfold loadWord
    rw [stack,entry.segments,entry.memory]
  refine ⟨run.returned.trans caller,by rw [run.stack,stack],run.pair,
    (run.registers .di (by decide) (by decide) (by decide) (by decide)).trans entry.marker,
    run.context,run.code,run.segments.trans entry.segments,run.direction.trans entry.direction,
    run.interrupt.trans entry.interrupt,run.trap.trans entry.trap,
    (fun reg notAx notDx notSi notDi notSp => (run.registers reg notAx notDx notSi notSp).trans
      (entry.registers reg notAx notSi notDi)),?_,run.queue,run.teletype⟩
  intro point protection
  have middleProtected : PrintBootProtected reserve middle point := by
    unfold PrintBootProtected
    rw [stack]
    exact protection
  exact (run.bytes point middleProtected).trans (congrFun entry.memory point)

end SectorLisp.X86

#print axioms SectorLisp.X86.print_character_object_return
#print axioms SectorLisp.X86.print_arguments_cr_return
