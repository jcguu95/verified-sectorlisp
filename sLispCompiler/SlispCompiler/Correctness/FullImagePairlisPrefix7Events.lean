import SlispCompiler.Correctness.FullImagePairlisDataFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Source fetch selects the nonempty branch; the same seven instructions
344→240 derive both Cons arguments and preserve every original caller word. -/
theorem fullCompile_pairlis_prefix7_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve childReserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344) (covered : 4+childReserve≤reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (floor : 4100≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ allocation : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary allocation) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch allocation.bus.machine.arch ∧
      FullImagePairlisConsEntryPost image semantic before.bus.machine.arch allocation.bus.machine.arch limit childReserve p ps q qs localEnvironment ∧
      DataBytesLoaded image allocation.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before allocation := by
  obtain ⟨dispatchEvents,dispatchRun,dispatchCore,dispatchArch,dispatchCommon,dispatchFrame,dispatchIp,dispatchWords,dispatchQuiet⟩ :=
    fullCompile_pairlis_dispatch2_events auxiliary profiles haltProfile waitProfile compiled pre entry platform quiet
  let dispatched := fullImagePairlisDispatch2Returned auxiliary profiles before
  have nonzero : before.bus.machine.arch.regs .di≠0 := by
    rw [parameterWord];exact fullImage_pairlis_parameter_nonzero pre.representation.runtime.evaluation.heap parameterCell
  have ip : dispatched.bus.machine.arch.ip=348 := by rw [if_neg nonzero] at dispatchIp;exact dispatchIp
  obtain ⟨lodsRun,lodsCore,lodsCommon,lodsCar,lodsField,lodsWords,lodsQuiet⟩ :=
    fullCompile_pairlis_lods_source_events (before := dispatched) profiles haltProfile waitProfile compiled dispatchCommon ip argumentCell
      ((congrFun dispatchFrame.registers .si).trans argumentWord) platform {dispatchQuiet with inputs := rfl}
  let loaded := fullImagePairlisLodsReturned profiles dispatched
  have loadedArch : loaded.bus.machine.arch=SectorLisp.X86.pairlisArgument dispatched.bus.machine.arch :=
    (fullImage_pairlis_lods_returned_arch profiles dispatched).trans (fullImage_pairlis_lods_arch dispatched.bus.machine.arch)
  have di : loaded.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters := by
    rw [loadedArch];exact (congrFun dispatchFrame.registers .di).trans parameterWord
  obtain ⟨prepEvents,prepRun,prepCore,prepArch,prepPost,prepQuiet⟩ :=
    fullCompile_pairlis_prep4_events (before := loaded) profiles haltProfile waitProfile compiled lodsCommon covered parameterCell argumentCell di lodsField lodsCar
      platform {lodsQuiet with inputs := rfl}
  let allocation := fullImagePairlisPrep4Returned profiles loaded
  have sp : loaded.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [loadedArch];exact congrFun dispatchFrame.registers .sp
  have loadedData : DataBytesLoaded image loaded.bus.machine.arch := by
    intro i byte member;rw [loadedArch];change dispatched.bus.machine.arch.memory _=_;rw [dispatchFrame.memory];exact data i byte member
  have ds : loaded.bus.machine.arch.segments .ds=0x7c0 := lodsCommon.representation.runtime.evaluation.heap.ds
  have ss : loaded.bus.machine.arch.segments .ss=0x7c0 := by rw [lodsCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lastData : DataBytesLoaded image allocation.bus.machine.arch := by
    rw [prepArch];exact loadedData.fullImage_pairlis_prep4 compiled ds ss (by rw [sp];exact floor) (by rw [sp];exact pre.room.upper)
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord allocation.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (prepPost.callerWords offset (by rw [sp];exact above) bounded).trans ((lodsWords offset).trans (dispatchWords offset))
  have post : FullImagePairlisConsEntryPost image semantic before.bus.machine.arch allocation.bus.machine.arch limit childReserve p ps q qs localEnvironment :=
    ⟨prepPost.common,prepPost.entry,prepPost.argumentCar,prepPost.parameterCar,prepPost.argumentTail,prepPost.parameterTail,prepPost.returnWord,
      prepPost.stack.trans (congrArg (fun word : Word => word-2-2) sp),callers⟩
  exact ⟨allocation,_,RunControl.steps_trans dispatchRun (RunControl.steps_trans (.next lodsRun (.refl _)) prepRun),
    fullImageGcArchitectureCore_steps_trans dispatchCore (fullImageGcArchitectureCore_steps_trans (.succ lodsCore (.zero _)) prepCore),post,lastData,
    {prepQuiet with inputs := prepQuiet.inputs.trans (lodsQuiet.inputs.trans dispatchQuiet.inputs)}⟩

end SlispCompiler.Correctness
