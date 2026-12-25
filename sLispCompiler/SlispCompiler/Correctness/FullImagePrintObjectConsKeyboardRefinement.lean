import SlispCompiler.Correctness.FullImagePrintCellOpenExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintCellSourceFields

/- Cell object constructor of mutual PRINT induction, using its uniform list IH.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_object_cons_keyboard_refinement
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {address sourceReserve limit : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List SectorLisp.X86.TeletypeRequest} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (meaning : AssemblyPrinter.PrintListBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      address 40 registers out requests sourceReserve)
    (listIH : FullImagePrintListKeyboardRefinement image semantic address 40 registers out requests sourceReserve limit
      environment profiles haltProfile waitProfile) :
    FullImagePrintObjectKeyboardRefinement image semantic (.cell address) registers out requests sourceReserve limit
      environment profiles haltProfile waitProfile := by
  intro world before spare keyboardCursor pre data stub keyboard entry si pair platform quiet
  obtain ⟨head,tail,fetched⟩ := print_object_budget_cell_fetch (AssemblyPrinter.PrintObjectBudget.cons meaning)
  have bound : address<8192 := by
    have allocated := pre.representation.runtime.evaluation.heap.domain address head tail fetched
    have capacity := pre.representation.runtime.evaluation.heap.capacity
    omega
  have negative : decide (32768≤(SectorLisp.X86.encodePtr (.cell address)).toNat)=true := by
    simp only [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell_toNat bound,decide_eq_true_eq];omega
  have at122 : before.bus.machine.arch.ip=122 := by
    have literal : before.bus.machine.arch.ip=BitVec.ofNat 16 122 := by
      simpa only [fullImagePrintObjectBodyEntry,negative,ite_true] using entry
    exact literal.trans rfl
  obtain ⟨opened,event0,run0,cpu0,core0,bios0,ip0,al0,ax0,regs0,segments0,memory0,flags0,pre0,data0,words0,quiet0⟩ :=
    fullCompile_print_cell_open_execution_bios_events world profiles haltProfile waitProfile compiled pre data at122 platform quiet
  have si0 : opened.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.cell address) := (regs0 .si (by decide)).trans si
  have dx0 : opened.bus.machine.arch.regs .dx=registers.dx :=
    (regs0 .dx (by decide)).trans (congrArg AssemblyPrinter.PrintRegisters.dx pair)
  obtain ⟨count,final,events1,run1,bios1,ip1,sp1,pair1,regs1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    listIH world opened spare keyboardCursor pre0 data0 (stub.memory_frame memory0) (keyboard.memory_frame memory0) ip0 si0 al0 dx0 platform {quiet0 with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append bios0 bios1
  refine ⟨1+count,final,_,RunControl.steps_trans (.next run0 (.refl _)) run1,?_,?_,?_,pair1,
    fun reg ax dx si sp => (regs1 reg ax dx si sp).trans (regs0 reg ax),pre1,data1,stub1,?_,
    {quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},keyboard1⟩
  · simpa only [List.nil_append] using bios
  · rw [ip1,regs0 .sp (by decide)];exact words0 _
  · rw [sp1,regs0 .sp (by decide)]
  · intro offset above bounded
    exact (words1 offset (by rw [regs0 .sp (by decide)];exact above) bounded).trans (words0 offset)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_object_cons_keyboard_refinement
