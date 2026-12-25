import SlispCompiler.Correctness.FullImageSourceHeadEvlisBiosInduction
import SlispCompiler.Correctness.FullImageSourceReturnResources
import SlispCompiler.Correctness.FullImageEvalAtomSourceLiveBiosEvents

/- Arbitrary finite source Evlis with changing heaps, BIOS worlds and observations
joins the common live-return contract. Its uniform head implementation is an
explicit open mutual proof obligation, not a selected successful history.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_source_head_evlis_live_bios_events
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {allowed : AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent → Prop}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment value : Ptr} {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {rounds : Nat}
    (source : SourceHeadEvlisDerivation allowed reader printer semantic items localEnvironment output value observations worldBefore worldAfter rounds)
    {text : String} {image : Image} {before : InputControl.State Memory} {limit minimumReserve spareReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (minimumReserve+6*rounds+spareReserve) localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (itemsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next items)
    (capacity : output.eval.data.next<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (nativeMinimum : 15904≤minimumReserve)
    (heads : FullImageSourceHeadsBiosRefine allowed reader printer image limit minimumReserve environment profiles haltProfile waitProfile)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis reader printer semantic items localEnvironment output value observations ∧
      FullImageEvalSourceLiveReturn image output before final limit (minimumReserve+6*rounds+spareReserve) localEnvironment value ∧
      DataBytesLoaded image final.bus.machine.arch := by
  obtain ⟨final,count,events,run,core,bios,returned⟩ :=
    fullCompile_source_head_evlis_bios_events reader printer auxiliary profiles haltProfile waitProfile source compiled pre data entry
      itemsWord itemsBound capacity staticBound invariant nativeMinimum heads upper platform quiet
  have common := pre.source_evlis_return source.source returned.common returned.returnSP upper
  have boundary := fullCompile_initial_stack_boundary compiled returned.data common.dataSegment
  exact ⟨final,count,events,run,core,bios,source.source,
    ⟨returned.resultWord,returned.resultBound,returned.returnIP,returned.returnSP,common,boundary,returned.callerWords,returned.quiet⟩,
    returned.data⟩

end SlispCompiler.Correctness
