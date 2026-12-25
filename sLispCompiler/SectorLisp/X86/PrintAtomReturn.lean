import SectorLisp.X86.PrintReturnPost
import SectorLisp.X86.PrintAtomProcedure
import SectorLisp.X86.PrintFirmwareEnvironment

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The existing actual name return instantiates the shared recursive
printer shape with its proved eight-byte reserve. -/
theorem print_name_return_post {context : PrintContext} {before out : State}
    {world after : BiosWorld} {name : List Byte}
    (post : PrintNamePost context name before out world after) :
    PrintReturnPost context 8 (nameRegisters name (printRegistersOf before))
      (nameRequests context name) before out world after := by
  exact ⟨post.returned,post.stack,post.pair,post.context,post.code,post.segments,
    post.direction,post.interrupt,post.trap,post.registers,post.bytes,post.queue,post.teletype⟩

/-- Counted atom170 base for the shared printer return. The dependent name
certificate is retained while caller/heap frames are attached; this wrapper
adds no machine step beyond atom entry's exact `2+nameCount`. -/
theorem print_atom_return_execution_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=170) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (firmwareAuxiliary byteAuxiliary pointerAuxiliary : Bool) :
    ∃ nameCount out after,
      PrintNameCountedCertificate context byteAuxiliary name
        (printPointerDispatch pointerAuxiliary before) out world after nameCount ∧
      ArchitectureCore.Steps (2+nameCount) before out ∧
      BiosExecution (2+nameCount) before out world after
        ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintReturnPost context 8 (nameRegisters name (printRegistersOf before))
        (nameRequests context name) before out world after ∧ MachineHeap out heap next := by
  have supply := print_firmware_name_supply environment firmwareAuxiliary
  obtain ⟨nameCount,out,after,certificate,cpu,bios,namePost⟩ :=
    print_atom_entry_execution_counted (world := world)
      supply code entry cs heapRep.ds ss direction lower upper rep represented source separate
      byteAuxiliary pointerAuxiliary
  have post := print_name_return_post namePost
  exact ⟨nameCount,out,after,certificate,cpu,bios,post,print_return_heap heapRep post upper⟩

/-- Atom170 is the concrete finite base for the shared printer return:
actual instructions and firmware derive the result, requests, full heap and
caller shape. This statement contains no supplied atom-machine IH. -/
theorem print_atom_return_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=170) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (firmwareAuxiliary byteAuxiliary pointerAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintReturnPost context 8 (nameRegisters name (printRegistersOf before))
        (nameRequests context name) before out world after ∧ MachineHeap out heap next := by
  obtain ⟨nameCount,out,after,certificate,cpu,bios,post,heapOut⟩ :=
    print_atom_return_execution_counted (world := world) environment heapRep code entry cs ss direction
      lower upper rep represented source separate firmwareAuxiliary byteAuxiliary pointerAuxiliary
  exact ⟨2+nameCount,out,after,cpu,bios,post,heapOut⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_return_post
#print axioms SectorLisp.X86.print_atom_return_execution_counted
#print axioms SectorLisp.X86.print_atom_return_execution
