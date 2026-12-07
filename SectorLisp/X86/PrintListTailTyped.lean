import SectorLisp.X86.PrintListTailDispatch
import SectorLisp.X86.PrintListHeadCompose

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printListTailCount : Ptr → Nat
  | .cell _ => 4
  | .atom _ => 5

def printListTailState (auxiliary : Bool) (before : State) : Ptr → State
  | .cell _ => printListTailSign auxiliary before
  | .atom _ => printListTailEmpty auxiliary before

def printListTailTarget : Ptr → Word
  | .cell _ => 124
  | .atom offset => if offset=0 then 145 else 140

/-- POP/TEST/branches preserve RAM and CX; every represented cons field
therefore survives this actual tail dispatch. -/
theorem print_list_tail_heap {before out : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (post : PrintListTailPost before out) :
    MachineHeap out heap next := by
  refine ⟨(congrFun post.segments .ds).trans rep.ds,rep.capacity,
    (post.registers .cx (by decide) (by decide) (by decide)).trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.encoded address car cdr cell

/-- The saved bounded pointer determines the actual sign/NIL branches.
Cells execute four instructions to124; NIL and other atoms execute five to
145 or140. No semantic branch or successor endpoint is an input premise. -/
theorem print_list_tail_typed_execution {before : State} {next : Nat} {tail : Ptr}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131) (capacity : next<8192)
    (bound : PtrInHeap next tail) (stored : loadWord before .ss (before.regs .sp)=encodePtr tail)
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps (printListTailCount tail) before (printListTailState auxiliary before tail) ∧
    BiosExecution (printListTailCount tail) before (printListTailState auxiliary before tail) world world [] ∧
    RuntimeCodeLoaded (printListTailState auxiliary before tail) ∧
    PrintListTailPost before (printListTailState auxiliary before tail) ∧
    (printListTailState auxiliary before tail).ip=printListTailTarget tail ∧
    (printListTailState auxiliary before tail).regs .si=encodePtr tail := by
  cases tail with
  | atom offset =>
    have offsetBound : offset<32768 := bound
    have wordBound : (loadWord before .ss (before.regs .sp)).toNat<32768 := by
      rw [stored]
      change offset%65536<32768
      omega
    have zeroIff : encodePtr (.atom offset)=0 ↔ offset=0 := by
      constructor
      · intro zero
        have words := congrArg BitVec.toNat zero
        change offset%65536=0 at words
        omega
      · intro zero
        subst offset
        rfl
    have run := print_list_tail_empty_execution code entry auxiliary world wordBound
    refine ⟨run.1,run.2.1,run.2.2.1,run.2.2.2.1,?_,?_⟩
    · simpa only [printListTailState,printListTailTarget,stored,zeroIff] using run.2.2.2.2
    · exact run.2.2.2.1.source.trans stored
  | cell address =>
    have addressBound : address<8192 := Nat.lt_trans bound capacity
    have high : 32768≤(loadWord before .ss (before.regs .sp)).toNat := by
      rw [stored]
      change 32768≤(encodeCell address).toNat
      rw [encodeCell_toNat addressBound]
      omega
    have run := print_list_tail_sign_execution code entry auxiliary world
    refine ⟨run.1,run.2.1,run.2.2.1,run.2.2.2,?_,?_⟩
    · simpa only [printListTailState,printListTailTarget,if_pos high] using print_list_tail_sign_ip auxiliary entry
    · exact run.2.2.2.source.trans stored

/-- The head's saved encoded CDR supplies the typed dispatch's actual stack
word. POP restores the original list SP, and the chosen target follows from
that CDR's bounded encoding. -/
theorem print_list_tail_from_head {context : AssemblyPrinter.PrintContext} {reserve : Nat}
    {registers : AssemblyPrinter.PrintRegisters} {requests : List TeletypeRequest}
    {origin before : State} {world after : BiosWorld} {heap : Heap} {next : Nat} {tail : Ptr}
    (head : PrintListHeadPost context reserve registers requests (encodePtr tail) origin before world after)
    (rep : MachineHeap before heap next) (bound : PtrInHeap next tail)
    (lower : 524≤(origin.regs .sp).toNat) (auxiliary : Bool) :
    ArchitectureCore.Steps (printListTailCount tail) before (printListTailState auxiliary before tail) ∧
    BiosExecution (printListTailCount tail) before (printListTailState auxiliary before tail) after after [] ∧
    RuntimeCodeLoaded (printListTailState auxiliary before tail) ∧
    MachineHeap (printListTailState auxiliary before tail) heap next ∧
    PrintListTailPost before (printListTailState auxiliary before tail) ∧
    (printListTailState auxiliary before tail).ip=printListTailTarget tail ∧
    (printListTailState auxiliary before tail).regs .sp=origin.regs .sp ∧
    (printListTailState auxiliary before tail).regs .si=encodePtr tail := by
  have stored : loadWord before .ss (before.regs .sp)=encodePtr tail := by
    rw [head.stack]
    exact head.savedTail
  have run := print_list_tail_typed_execution head.code head.entry rep.capacity bound stored auxiliary after
  have post := run.2.2.2.1
  have cancel : (origin.regs .sp-2)+2=origin.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (origin.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stack : (printListTailState auxiliary before tail).regs .sp=origin.regs .sp := by
    rw [post.stack,head.stack]
    exact cancel
  exact ⟨run.1,run.2.1,run.2.2.1,print_list_tail_heap rep post,post,run.2.2.2.2.1,
    stack,run.2.2.2.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_tail_heap
#print axioms SectorLisp.X86.print_list_tail_typed_execution
#print axioms SectorLisp.X86.print_list_tail_from_head
