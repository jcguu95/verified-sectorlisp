import SectorLisp.X86.PrintNameProcedure
import SectorLisp.X86.PrintAtomBoundedUntil

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem name_return_register (before : State) (reg : Reg) (notSp : reg ≠ .sp) :
    (execute .ret 1 before).regs reg=before.regs reg := by
  simp [execute,setReg,setIp,notSp]

private theorem name_return_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

private theorem print_name_empty_post_at {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (direction : before.flags.direction=false) (rep : PrintContextRep context before)
    (represented : SymbolName before offset []) (source : before.regs .si=BitVec.ofNat 16 offset)
    (auxiliary : Bool) :
    PrintNamePost context [] before (execute .ret 1 (printAtomByte auxiliary before)) world world := by
  have nul : before.memory (physical (before.segments .ds) (before.regs .si))=0 := by
    rw [source]
    simpa using represented.terminator
  have byteTrace := print_atom_byte_execution code entry direction auxiliary world
  have post := byteTrace.2.2
  have retIp : (printAtomByte auxiliary before).ip=179 := by
    simpa only [nul,ite_true] using post.entry
  have retRun : BiosExecution 1 (printAtomByte auxiliary before)
      (execute .ret 1 (printAtomByte auxiliary before)) world world [] :=
    (print_atom_site_execution post.code .ret retIp false world).2
  have run : BiosExecution 4 before (execute .ret 1 (printAtomByte auxiliary before)) world world [] := by
    simpa only [List.nil_append] using bios_execution_append byteTrace.2.1 retRun
  have stackBefore : (printAtomByte auxiliary before).regs .sp=before.regs .sp :=
    post.registers .sp (by decide) (by decide)
  have returned : (execute .ret 1 (printAtomByte auxiliary before)).ip=
      loadWord before .ss (before.regs .sp) := by
    change loadWord (printAtomByte auxiliary before) .ss ((printAtomByte auxiliary before).regs .sp)= _
    unfold loadWord
    rw [post.memory,post.segments,stackBefore]
  have stack : (execute .ret 1 (printAtomByte auxiliary before)).regs .sp=before.regs .sp+2 := by
    change (printAtomByte auxiliary before).regs .sp+2= _
    rw [stackBefore]
  have sourceOut : (execute .ret 1 (printAtomByte auxiliary before)).regs .si=before.regs .si+1 :=
    (name_return_register _ .si (by decide)).trans post.source
  have ax : (execute .ret 1 (printAtomByte auxiliary before)).regs .ax=replaceLow (before.regs .ax) 0 := by
    rw [name_return_register _ .ax (by decide),post.accumulator,nul]
  have dx : (execute .ret 1 (printAtomByte auxiliary before)).regs .dx=before.regs .dx :=
    (name_return_register _ .dx (by decide)).trans (post.registers .dx (by decide) (by decide))
  have pair : printRegistersOf (execute .ret 1 (printAtomByte auxiliary before))=
      nameRegisters [] (printRegistersOf before) := by
    change PrintRegisters.mk _ _=PrintRegisters.mk _ _
    rw [ax,dx]
    rfl
  have bx : (execute .ret 1 (printAtomByte auxiliary before)).regs .bx=before.regs .bx :=
    (name_return_register _ .bx (by decide)).trans (post.registers .bx (by decide) (by decide))
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp →
      (execute .ret 1 (printAtomByte auxiliary before)).regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (name_return_register _ reg notSp).trans (post.registers reg notAx notSi)
  have bytes : ∀ point, PrintNameBootProtected before point →
      (execute .ret 1 (printAtomByte auxiliary before)).memory point=before.memory point := by
    intro point protection
    exact congrFun post.memory point
  have output : PrintNamePost context [] before (execute .ret 1 (printAtomByte auxiliary before)) world world :=
    ⟨returned,stack,sourceOut,pair,name_return_context rep bx,post.code,post.segments,
      post.direction,post.interrupt,post.trap,registers,bytes,rfl,
      by simp [nameRequests]⟩
  exact output

/-- Every actual174 first-SP-return on an empty represented name reads the
real NUL, keeps the observed TEST AF, then takes179 RET. Caller return, full
PrintNamePost, exactfour instructions and empty events follow from that same
run. No supplied output, successful callee, firmware or selected AF premise. -/
theorem print_name_empty_observed_first_return {context : PrintContext} {before out : State}
    {world after : BiosWorld} {offset count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (direction : before.flags.direction=false) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset [])
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (run : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ auxiliary : Bool,
      count=4 ∧ out=execute .ret 1 (printAtomByte auxiliary before) ∧ events=[] ∧
      PrintNamePost context [] before out world after ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,prefixCount,prefixCost,prefixTail,post⟩ :=
    print_atom_bounded_until_byte code entry direction (Nat.le_refl _) excluded run
  have nul : before.memory (physical (before.segments .ds) (before.regs .si))=0 := by
    rw [source]
    simpa using represented.terminator
  have retIp : (printAtomByte auxiliary before).ip=179 := by
    simpa only [nul,ite_true] using post.entry
  have prefixSp : (printAtomByte auxiliary before).regs .sp=before.regs .sp :=
    post.registers .sp (by decide) (by decide)
  obtain ⟨retAuxiliary,remaining,retCost,retTail⟩ :=
    print_atom_until_cpu_head post.code .ret retIp
      (excluded _ (by simpa only [prefixSp] using Nat.le_refl (before.regs .sp).toNat)) prefixTail
  change BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (execute .ret 1 (printAtomByte auxiliary before)) out world after events at retTail
  have actualSp : (execute .ret 1 (printAtomByte auxiliary before)).regs .sp=before.regs .sp+2 := by
    change (printAtomByte auxiliary before).regs .sp+2=before.regs .sp+2
    rw [prefixSp]
  have crossed : (before.regs .sp).toNat<((execute .ret 1 (printAtomByte auxiliary before)).regs .sp).toNat := by
    rw [actualSp]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    omega
  obtain ⟨remainingZero,sameOut,sameAfter,eventsEmpty⟩ := bios_until_at_stop retTail crossed
  cases sameOut
  cases sameAfter
  exact ⟨auxiliary,by omega,rfl,eventsEmpty,
    print_name_empty_post_at code entry direction rep represented source auxiliary,
    bios_until_steps run,bios_until_raw run⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_empty_observed_first_return
