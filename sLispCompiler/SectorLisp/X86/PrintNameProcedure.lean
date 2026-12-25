import SectorLisp.X86.PrintNameHead

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

structure PrintNamePost (printContext : PrintContext) (name : List Byte)
    (before out : State) (world after : BiosWorld) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  source : out.regs .si=before.regs .si+BitVec.ofNat 16 (name.length+1)
  pair : printRegistersOf out=nameRegisters name (printRegistersOf before)
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++nameRequests printContext name

/-- A dependent count certificate for the whole finite name loop. Each cons
node retains the actual character firmware witness, its real intermediate
machine/world, exact head execution and the recursively certified tail count.
The four-step empty-name return is represented separately. -/
inductive PrintNameCountedCertificate (context : PrintContext) (byteAuxiliary : Bool) :
    List Byte → State → State → BiosWorld → BiosWorld → Nat → Prop where
  | nil {before out : State} {world : BiosWorld}
      (cpu : ArchitectureCore.Steps 4 before out)
      (bios : BiosExecution 4 before out world world [])
      (post : PrintNamePost context [] before out world world) :
      PrintNameCountedCertificate context byteAuxiliary [] before out world world 4
  | cons {byte : Byte} {rest : List Byte} {before middle out : State}
      {world next after : BiosWorld} {tailCount : Nat}
      (firmware : PrintCharacterFirmware
        (printAtomCall (printAtomByte byteAuxiliary before)) world)
      (headCpu : ArchitectureCore.Steps (firmware.count+6) before middle)
      (headBios : BiosExecution (firmware.count+6) before middle world next
        ((characterRequests context byte).map BiosEvent.teletype))
      (headPost : PrintNameHeadPost context before middle byte)
      (character : readByteReg (printAtomCall (printAtomByte byteAuxiliary before)) .al=byte)
      (tail : PrintNameCountedCertificate context byteAuxiliary rest middle out next after tailCount)
      (post : PrintNamePost context (byte::rest) before out world after) :
      PrintNameCountedCertificate context byteAuxiliary (byte::rest) before out world after
        (firmware.count+6+tailCount)

private theorem name_return_register (before : State) (reg : Reg) (notSp : reg ≠ .sp) :
    (execute .ret 1 before).regs reg=before.regs reg := by
  simp [execute,setReg,setIp,notSp]

private theorem name_return_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- The empty remaining name reads the represented NUL, then takes the real
TEST/JNE fallthrough and RET. AL is cleared, AH and DX are retained, and SI
includes the NUL byte. No firmware or successful interpreter return is assumed. -/
theorem print_name_empty_execution {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (direction : before.flags.direction=false) (rep : PrintContextRep context before)
    (represented : SymbolName before offset []) (source : before.regs .si=BitVec.ofNat 16 offset)
    (auxiliary : Bool) :
    ∃ out, ArchitectureCore.Steps 4 before out ∧ BiosExecution 4 before out world world [] ∧
      PrintNamePost context [] before out world world := by
  have nul : before.memory (physical (before.segments .ds) (before.regs .si))=0 := by
    rw [source]
    simpa using represented.terminator
  have prefixRun := print_atom_byte_execution code entry direction auxiliary world
  have post := prefixRun.2.2
  have retIp : (printAtomByte auxiliary before).ip=179 := by
    simpa only [nul,ite_true] using post.entry
  have retRun : BiosExecution 1 (printAtomByte auxiliary before)
      (execute .ret 1 (printAtomByte auxiliary before)) world world [] :=
    (print_atom_site_execution post.code .ret retIp false world).2
  have run : BiosExecution 4 before (execute .ret 1 (printAtomByte auxiliary before)) world world [] := by
    simpa only [List.nil_append] using bios_execution_append prefixRun.2.1 retRun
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
  exact ⟨execute .ret 1 (printAtomByte auxiliary before),bios_execution_steps run,run,output⟩

/-- Complete finite name-loop execution from174. The only recursion is
induction over the actual represented byte name. Every byte contributes its
real interpreter instructions and finite firmware execution; the original
return word, ordered requests and raw AX/DX name semantics are derived. -/
theorem print_name_procedure_counted (supply : PrintNameFirmwareSupply) (name : List Byte)
    (byteAuxiliary pointerAuxiliary : Bool) {context : PrintContext} :
    ∀ {before : State} {world : BiosWorld} {offset : Nat},
      RuntimeCodeLoaded before → before.ip=174 →
      before.segments .cs=0x7c0 → before.segments .ds=0x7c0 → before.segments .ss=0x7c0 →
      before.flags.direction=false → 520≤(before.regs .sp).toNat →
      (before.regs .sp).toNat+1<32768 → PrintContextRep context before →
      SymbolName before offset name → before.regs .si=BitVec.ofNat 16 offset →
      offset+name.length<(before.regs .sp).toNat-8 →
      ∃ count out after,
        PrintNameCountedCertificate context byteAuxiliary name before out world after count ∧
        ArchitectureCore.Steps count before out ∧
        BiosExecution count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
        PrintNamePost context name before out world after := by
  induction name with
  | nil =>
    intro before world offset code entry cs ds ss direction lower upper rep represented source separate
    obtain ⟨out,cpu,bios,post⟩ := print_name_empty_execution (world := world) code entry direction rep represented source byteAuxiliary
    have canonicalBios : BiosExecution 4 before out world world
        ((nameRequests context []).map BiosEvent.teletype) := by
      simpa only [nameRequests,List.flatMap_nil,List.map_nil] using bios
    exact ⟨4,out,world,.nil cpu bios post,cpu,canonicalBios,post⟩
  | cons byte rest ih =>
    intro before world offset code entry cs ds ss direction lower upper rep represented source separate
    obtain ⟨firmware,middle,middleWorld,headCpu,headBios,headPost,wholeName,tailName,tailSource,headQueue,headOutput⟩ :=
      print_name_head_execution_counted (world := world) supply code entry cs ds ss direction lower upper rep represented source separate
        byteAuxiliary pointerAuxiliary
    have firstByte := print_symbol_name_head represented source
    have byteExecution := print_atom_byte_execution code entry direction byteAuxiliary world
    have bytePost := byteExecution.2.2
    have callRegisters := print_atom_call_registers (printAtomByte byteAuxiliary before)
    have character : readByteReg (printAtomCall (printAtomByte byteAuxiliary before)) .al=byte := by
      change BitVec.ofNat 8
        (((printAtomCall (printAtomByte byteAuxiliary before)).regs .ax).toNat/1)=byte
      rw [callRegisters.2.1 .ax (by decide)]
      exact bytePost.character.trans firstByte
    have middleCS : middle.segments .cs=0x7c0 := (congrFun headPost.segments .cs).trans cs
    have middleDS : middle.segments .ds=0x7c0 := (congrFun headPost.segments .ds).trans ds
    have middleSS : middle.segments .ss=0x7c0 := (congrFun headPost.segments .ss).trans ss
    have middleDirection : middle.flags.direction=false := headPost.direction.trans direction
    have tailSeparate : offset+1+rest.length<(middle.regs .sp).toNat-8 := by
      rw [headPost.stack]
      simp only [List.length_cons] at separate
      omega
    obtain ⟨tailCount,out,after,tailCertificate,tailCpu,tailBios,tailPost⟩ :=
      ih (before := middle) (world := middleWorld) (offset := offset+1)
        headPost.code headPost.entry middleCS middleDS middleSS middleDirection
        (by rw [headPost.stack]; exact lower) (by rw [headPost.stack]; exact upper)
        headPost.context tailName tailSource tailSeparate
    have run : BiosExecution (firmware.count+6+tailCount) before out world after
        ((nameRequests context (byte::rest)).map BiosEvent.teletype) := by
      simpa only [nameRequests,List.flatMap_cons,List.map_append] using bios_execution_append headBios tailBios
    have saved : loadWord middle .ss (before.regs .sp)=loadWord before .ss (before.regs .sp) :=
      print_name_caller_word headPost.segments ss headPost.bytes (Nat.le_refl _) upper
    have returned : out.ip=loadWord before .ss (before.regs .sp) := by
      rw [tailPost.returned,headPost.stack]
      exact saved
    have stack : out.regs .sp=before.regs .sp+2 := by
      rw [tailPost.stack,headPost.stack]
    have widths : (1 : Word)+BitVec.ofNat 16 (rest.length+1)=
        BitVec.ofNat 16 ((byte::rest).length+1) := by
      change BitVec.ofNat 16 1+BitVec.ofNat 16 (rest.length+1)= _
      rw [BitVec.ofNat_add_ofNat]
      congr 1
      simp only [List.length_cons]
      omega
    have sourceOut : out.regs .si=before.regs .si+BitVec.ofNat 16 ((byte::rest).length+1) := by
      rw [tailPost.source,headPost.source,BitVec.add_assoc,widths]
    have pair : printRegistersOf out=nameRegisters (byte::rest) (printRegistersOf before) := by
      simpa only [nameRegisters,headPost.pair] using tailPost.pair
    have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
      intro reg notAx notDx notSi notSp
      exact (tailPost.registers reg notAx notDx notSi notSp).trans
        (headPost.registers reg notAx notDx notSi notSp)
    have bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point := by
      intro point protection
      exact (tailPost.bytes point (print_name_protection_transport headPost.stack protection)).trans
        (headPost.bytes point protection)
    have output : after.teletype=world.teletype++nameRequests context (byte::rest) := by
      rw [tailPost.teletype,headOutput]
      simp only [nameRequests,List.flatMap_cons,List.append_assoc]
    have post : PrintNamePost context (byte::rest) before out world after :=
      ⟨returned,stack,sourceOut,pair,tailPost.context,tailPost.code,
        tailPost.segments.trans headPost.segments,tailPost.direction.trans headPost.direction,
        tailPost.interrupt.trans headPost.interrupt,tailPost.trap.trans headPost.trap,
        registers,bytes,tailPost.queue.trans headQueue,output⟩
    exact ⟨firmware.count+6+tailCount,out,after,
      .cons firmware headCpu headBios headPost character tailCertificate post,
      bios_execution_steps run,run,post⟩

/-- Backward-compatible existential interface obtained by erasing the
dependent firmware/count certificate. -/
theorem print_name_procedure (supply : PrintNameFirmwareSupply) (name : List Byte)
    (byteAuxiliary pointerAuxiliary : Bool) {context : PrintContext} :
    ∀ {before : State} {world : BiosWorld} {offset : Nat},
      RuntimeCodeLoaded before → before.ip=174 →
      before.segments .cs=0x7c0 → before.segments .ds=0x7c0 → before.segments .ss=0x7c0 →
      before.flags.direction=false → 520≤(before.regs .sp).toNat →
      (before.regs .sp).toNat+1<32768 → PrintContextRep context before →
      SymbolName before offset name → before.regs .si=BitVec.ofNat 16 offset →
      offset+name.length<(before.regs .sp).toNat-8 →
      ∃ count out after,
        ArchitectureCore.Steps count before out ∧
        BiosExecution count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
        PrintNamePost context name before out world after := by
  intro before world offset code entry cs ds ss direction lower upper rep represented source separate
  obtain ⟨count,out,after,certificate,cpu,bios,post⟩ :=
    print_name_procedure_counted supply name byteAuxiliary pointerAuxiliary code entry cs ds ss direction
      lower upper rep represented source separate
  exact ⟨count,out,after,cpu,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_empty_execution
#print axioms SectorLisp.X86.print_name_procedure_counted
#print axioms SectorLisp.X86.print_name_procedure
