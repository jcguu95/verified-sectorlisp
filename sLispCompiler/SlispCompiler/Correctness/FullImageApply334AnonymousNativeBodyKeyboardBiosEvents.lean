import SlispCompiler.Correctness.FullImageApply334AnonymousNativeBodyKeyboardCpuEvents
import SectorLisp.X86.BiosExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Actual Apply334 event/Core/BIOS prefix with arbitrary caller return.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply334_anonymous_native_body_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve address : Nat}
    {values localEnvironment tag functionTail parameters savedBodyTail ignored bodyTail body rest extended : Ptr} {out : Lisp.State}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld cursor)
    (entry : before.bus.machine.arch.ip=334)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.cell address))
    (valuesWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (parameterCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (paired : AssemblyLisp.Pairlis semantic.eval.data parameters values localEnvironment out extended)
    (currentTail : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval bodyTail=some (body,rest))
    (covered : 2+childReserve≤reserve) (nativeReserve : 15910≤childReserve)
    (capacity : out.next<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rounds final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (41*rounds+12) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (41*rounds+12) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit childReserve extended ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap out.next body ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr extended ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch biosWorld cursor := by
  obtain ⟨rounds,final,events,run,cpu,post⟩ :=
    fullCompile_apply334_anonymous_native_body_keyboard_cpu_events auxiliary profiles haltProfile waitProfile compiled pre stub keyboard entry functionWord functionBound valuesWord
      functionCell parameterCell paired currentTail currentBody covered nativeReserve capacity staticBound upper data platform quiet
  exact ⟨rounds,final,events,run,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu biosWorld,post⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply334_anonymous_native_body_keyboard_bios_events
