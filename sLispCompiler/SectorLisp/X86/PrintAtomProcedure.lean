import SectorLisp.X86.PrintNameProcedure

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- An event-free classification prefix preserves the original name-loop
caller contract and the same original-SP protected-byte region. -/
theorem print_control_name_post {context : PrintContext} {name : List Byte}
    {before middle out : State} {world after : BiosWorld}
    (frame : PrintAtomControlFrame before middle)
    (post : PrintNamePost context name middle out world after) :
    PrintNamePost context name before out world after := by
  have returned : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [post.returned]
    unfold loadWord
    rw [frame.memory,frame.segments,frame.registers]
  have stack : out.regs .sp=before.regs .sp+2 := by
    rw [post.stack,frame.registers]
  have source : out.regs .si=before.regs .si+BitVec.ofNat 16 (name.length+1) := by
    rw [post.source,frame.registers]
  have pair : printRegistersOf out=nameRegisters name (printRegistersOf before) := by
    rw [post.pair]
    unfold printRegistersOf
    rw [frame.registers]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (post.registers reg notAx notDx notSi notSp).trans (congrFun frame.registers reg)
  have bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point := by
    intro point protection
    exact (post.bytes point
      (print_name_protection_transport (congrFun frame.registers .sp) protection)).trans
      (congrFun frame.memory point)
  exact ⟨returned,stack,source,pair,post.context,post.code,post.segments.trans frame.segments,
    post.direction.trans frame.direction,post.interrupt.trans frame.interrupt,
    post.trap.trans frame.trap,registers,bytes,post.queue,post.teletype⟩

private theorem atom_context_frame {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Complete atom PrintObject170 execution with the dependent name-loop count
certificate retained. The outer `2` is exactly TEST SI/JS; `count` is the
same certified whole-name count, not a fresh existential replacement. -/
theorem print_atom_entry_execution_counted {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {name : List Byte}
    (supply : PrintNameFirmwareSupply) (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (byteAuxiliary pointerAuxiliary : Bool) :
    ∃ count out after,
      PrintNameCountedCertificate context byteAuxiliary name
        (printPointerDispatch pointerAuxiliary before) out world after count ∧
      ArchitectureCore.Steps (2+count) before out ∧
      BiosExecution (2+count) before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintNamePost context name before out world after := by
  have bound : (before.regs .si).toNat<32768 := by
    rw [source]
    simp only [BitVec.toNat_ofNat]
    have nameBound := represented.bound
    omega
  have start := print_pointer_dispatch_execution code entry pointerAuxiliary world
  have frame := start.2.2
  have atLoop := print_pointer_dispatch_ip pointerAuxiliary entry bound
  have loopCS : (printPointerDispatch pointerAuxiliary before).segments .cs=0x7c0 :=
    (congrFun frame.segments .cs).trans cs
  have loopDS : (printPointerDispatch pointerAuxiliary before).segments .ds=0x7c0 :=
    (congrFun frame.segments .ds).trans ds
  have loopSS : (printPointerDispatch pointerAuxiliary before).segments .ss=0x7c0 :=
    (congrFun frame.segments .ss).trans ss
  have loopDirection : (printPointerDispatch pointerAuxiliary before).flags.direction=false :=
    frame.direction.trans direction
  have loopSource : (printPointerDispatch pointerAuxiliary before).regs .si=BitVec.ofNat 16 offset :=
    (congrFun frame.registers .si).trans source
  have loopContext := atom_context_frame rep (congrFun frame.registers .bx)
  have loopName := print_control_name represented frame
  obtain ⟨count,out,after,certificate,cpu,bios,post⟩ :=
    print_name_procedure_counted supply name byteAuxiliary pointerAuxiliary
      (before := printPointerDispatch pointerAuxiliary before) (world := world) (offset := offset)
      start.2.1 atLoop loopCS loopDS loopSS loopDirection
      (by rw [frame.registers]; exact lower) (by rw [frame.registers]; exact upper)
      loopContext loopName loopSource (by rw [frame.registers]; exact separate)
  have run : BiosExecution (2+count) before out world after
      ((nameRequests context name).map BiosEvent.teletype) := by
    simpa only [List.nil_append] using bios_execution_append start.1 bios
  exact ⟨count,out,after,certificate,bios_execution_steps run,run,print_control_name_post frame post⟩

/-- Complete atom PrintObject170 execution: actual TEST SI/JS followed by
the finite name procedure. Pointer classification is derived from the actual
bounded represented offset. No atom printer machine IH is supplied. -/
theorem print_atom_entry_execution {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {name : List Byte}
    (supply : PrintNameFirmwareSupply) (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (byteAuxiliary pointerAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps (2+count) before out ∧
      BiosExecution (2+count) before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintNamePost context name before out world after := by
  obtain ⟨count,out,after,certificate,cpu,bios,post⟩ :=
    print_atom_entry_execution_counted (world := world) supply code entry cs ds ss direction lower upper
      rep represented source separate byteAuxiliary pointerAuxiliary
  exact ⟨count,out,after,cpu,bios,post⟩

/-- The actual atom execution realizes the finite PRINT relation at the
same offset-labelled name, including the raw returned register pair. This
connects the machine result to semantics rather than merely proving output
bytes for one fixture. -/
theorem print_atom_semantic_execution {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {name : List Byte} (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (lookup : names offset=some name) (supply : PrintNameFirmwareSupply)
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (byteAuxiliary pointerAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps (2+count) before out ∧
      BiosExecution (2+count) before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintNamePost context name before out world after ∧
      PrintObject context semantic names (.atom offset) (printRegistersOf before)
        (printRegistersOf out) (nameRequests context name) := by
  obtain ⟨count,out,after,cpu,bios,post⟩ := print_atom_entry_execution (world := world)
    supply code entry cs ds ss direction lower upper rep represented source separate byteAuxiliary pointerAuxiliary
  have meaning : PrintObject context semantic names (.atom offset) (printRegistersOf before)
      (printRegistersOf out) (nameRequests context name) := by
    rw [post.pair]
    exact .atom lookup represented.nonzero
  exact ⟨count,out,after,cpu,bios,post,meaning⟩

/-- The general atom post recovers the already observed EQ return0E00,
independently of incoming AX/DX. It does not normalize that word to NIL. -/
theorem print_atom_eq_return {context : PrintContext} {before out : State} {world after : BiosWorld}
    (post : PrintNamePost context [BitVec.ofNat 8 69,BitVec.ofNat 8 81] before out world after) :
    out.regs .ax=BitVec.ofNat 16 0x0e00 := by
  have result := congrArg PrintRegisters.ax post.pair
  exact result.trans (name_eq_return (printRegistersOf before))

end SectorLisp.X86

#print axioms SectorLisp.X86.print_control_name_post
#print axioms SectorLisp.X86.print_atom_entry_execution_counted
#print axioms SectorLisp.X86.print_atom_entry_execution
#print axioms SectorLisp.X86.print_atom_semantic_execution
#print axioms SectorLisp.X86.print_atom_eq_return
