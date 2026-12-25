import SlispCompiler.Correctness.FullImagePrintListHeadKeyboardEvents

/- Cons-tail constructor of the mutual machine induction, using uniform IHs.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_cons_keyboard_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {address tailAddress headReserve tailReserve limit : Nat} {head : Ptr} {marker : Byte}
    {registers middle out : AssemblyPrinter.PrintRegisters}
    {headRequests tailRequests : List SectorLisp.X86.TeletypeRequest}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (fetched : AssemblyLisp.fetch semantic.eval (.cell address)=some (head,.cell tailAddress))
    (headIH : FullImagePrintObjectKeyboardRefinement image semantic head (AssemblyPrinter.putCharacter registers marker)
      middle headRequests headReserve limit environment profiles haltProfile waitProfile)
    (tailIH : FullImagePrintListKeyboardRefinement image semantic tailAddress 32 middle out tailRequests tailReserve limit
      environment profiles haltProfile waitProfile) :
    FullImagePrintListKeyboardRefinement image semantic address marker registers out
      (AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests++tailRequests)
      (max (headReserve+4) tailReserve) limit environment profiles haltProfile waitProfile := by
  intro world before spare keyboardCursor pre data stub keyboard entry si al dx platform quiet
  have headCovered : headReserve+4≤max (headReserve+4) tailReserve := Nat.le_max_left _ _
  have tailCovered : tailReserve≤max (headReserve+4) tailReserve := Nat.le_max_right _ _
  obtain ⟨prefixCount,reentered,events0,run0,bios0,ip0,si0,sp0,al0,dx0,regs0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_list_head_keyboard_events world auxiliary testAuxiliary profiles haltProfile waitProfile
      compiled fetched headCovered headIH pre data stub keyboard entry si al dx platform quiet
  have bounds := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation fetched).1.2
  have tailBound : tailAddress<8192 := by
    have capacity := pre.representation.runtime.evaluation.heap.capacity
    change tailAddress<semantic.eval.data.next at bounds
    omega
  have negative : decide (32768≤(SectorLisp.X86.encodePtr (.cell tailAddress)).toNat)=true := by
    simp only [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell_toNat tailBound,decide_eq_true_eq];omega
  have tailEntry : reentered.bus.machine.arch.ip=124 := by
    rw [ip0]
    simp only [fullImagePrintTailTarget,negative,ite_true]
    rfl
  let tailSpare := max (headReserve+4) tailReserve-tailReserve+spare
  have reserveEq : 15904+tailReserve+tailSpare=15904+max (headReserve+4) tailReserve+spare := by
    dsimp [tailSpare];omega
  have tailPre : FullImageExecutionPre image semantic reentered.bus.machine.arch limit (15904+tailReserve+tailSpare) := by
    rw [reserveEq];exact pre0
  let afterPrefix : SectorLisp.X86.BiosWorld :=
    {world with teletype:=world.teletype++(AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests)}
  obtain ⟨tailCount,final,events1,run1,bios1,ip1,sp1,pair1,regs1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    tailIH afterPrefix reentered tailSpare keyboardCursor tailPre data0 stub0 ⟨keyboard0.queue,keyboard0.code,keyboard0.vector,keyboard0.stub⟩ tailEntry si0 al0 dx0 platform {quiet0 with inputs:=rfl}
  rw [reserveEq] at pre1
  have observed := SectorLisp.X86.bios_execution_append bios0 bios1
  refine ⟨prefixCount+tailCount,final,_,RunControl.steps_trans run0 run1,?_,?_,?_,pair1,
    fun reg ax dx si sp => (regs1 reg ax dx si sp).trans (regs0 reg ax dx si sp),pre1,data1,stub1,?_,
    {quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},⟨keyboard1.queue,keyboard1.code,keyboard1.vector,keyboard1.stub⟩⟩
  · simpa only [afterPrefix,List.append_assoc,List.map_append] using observed
  · rw [ip1,sp0];exact words0 _ (Nat.le_refl _) pre.room.upper
  · rw [sp1,sp0]
  · intro offset above bounded
    exact (words1 offset (by rw [sp0];exact above) bounded).trans (words0 offset above bounded)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cons_keyboard_refinement
