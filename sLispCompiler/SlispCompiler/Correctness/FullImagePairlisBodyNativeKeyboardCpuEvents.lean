import SlispCompiler.Correctness.FullImagePairlisUniformKeyboardCpuEvents
import SlispCompiler.Correctness.FullImageEvCadr4NativeCpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Finite original source PairlisCount followed by real EvCadr and the
compiler409 patch constructs native Eval with its source body/environment.
The same event and architecture witnesses preserve the original caller words. -/
theorem fullCompile_pairlis_body_native_keyboard_cpu_events {text : String} {image : Image}
    {source out : Lisp.State} {parameters arguments localEnvironment result : Ptr} {rounds : Nat}
    (run : AssemblyLisp.PairlisCount source parameters arguments localEnvironment out result rounds)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit baseReserve : Nat}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (sourceEq : semantic.eval.data=source)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit baseReserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {world : SectorLisp.X86.BiosWorld} {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world cursor)
    (entry : before.bus.machine.arch.ip=344)
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤baseReserve)
    (capacity : out.next<8192) (staticBound : image.initialHeap.size≤source.next)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    {saved ignored bodyTail body rest : Ptr}
    (savedWord : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr saved)
    (tailCell : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval saved=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval bodyTail=some (body,rest))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (41*rounds+6) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap out.next body ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  obtain ⟨middle,pairEvents,pairRun,pairCore,pairCommon,pairIp,pairDx,pairSp,pairWords,pairData,pairQuiet,pairStub,pairKeyboard⟩ :=
    fullCompile_pairlis_finite_uniform_keyboard_cpu_events run auxiliary profiles haltProfile waitProfile compiled sourceEq pre stub keyboard entry
      parameterWord argumentWord data nativeReserve capacity staticBound platform quiet
  have upperMiddle : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [pairSp];exact upper
  have savedMiddle : SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr saved := by
    rw [pairSp,pairWords _ (by omega) (by omega)];exact savedWord
  obtain ⟨final,bodyEvents,bodyRun,bodyCore,bodyCommon,bodyIp,bodyAx,bodyBound,bodyDi,bodySp,bodySi,bodyMemory,bodyReturn,bodyWords,bodyData,bodyQuiet⟩ :=
    fullCompile_evcadr4_native_cpu_events profiles haltProfile waitProfile compiled pairCommon pairIp upperMiddle savedMiddle tailCell bodyCell pairData platform
      {pairQuiet with inputs := rfl}
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [bodySp,pairSp]
  have remaining : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [bodyReturn,pairSp];exact pairWords _ (by bv_omega) (by bv_omega)
  have core : SectorLisp.X86.RuntimeCore.Steps (41*rounds+6) before.bus.machine.arch final.bus.machine.arch := by
    simpa only [fullImagePairlisInstructionCount,Nat.add_assoc] using fullImageConsCpu_steps_trans pairCore bodyCore
  exact ⟨final,_,RunControl.steps_trans pairRun bodyRun,core,bodyCommon,bodyIp,bodyAx,bodyBound,bodyCommon.environmentWord,
    bodyDi,stack,remaining,fun offset above bounded => (bodyWords offset).trans (pairWords offset above bounded),bodyData,
    {bodyQuiet with inputs := bodyQuiet.inputs.trans pairQuiet.inputs},pairStub.memory_frame bodyMemory,pairKeyboard.memory_frame bodyMemory⟩

/-- Original Pairlis semantics supplies the finite count; no successful
machine execution is an input to the constructed native body entry. -/
theorem fullCompile_pairlis_body_semantics_native_keyboard_cpu_events {text : String} {image : Image}
    {source out : Lisp.State} {parameters arguments localEnvironment result : Ptr}
    (run : AssemblyLisp.Pairlis source parameters arguments localEnvironment out result)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit baseReserve : Nat}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (sourceEq : semantic.eval.data=source)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit baseReserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {world : SectorLisp.X86.BiosWorld} {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world cursor)
    (entry : before.bus.machine.arch.ip=344)
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤baseReserve)
    (capacity : out.next<8192) (staticBound : image.initialHeap.size≤source.next)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    {saved ignored bodyTail body rest : Ptr}
    (savedWord : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr saved)
    (tailCell : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval saved=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval bodyTail=some (body,rest))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rounds, ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (41*rounds+6) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap out.next body ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics run
  obtain ⟨final,events,post⟩ := fullCompile_pairlis_body_native_keyboard_cpu_events counted auxiliary profiles haltProfile waitProfile
    compiled sourceEq pre stub keyboard entry parameterWord argumentWord data nativeReserve capacity staticBound upper savedWord tailCell bodyCell platform quiet
  exact ⟨rounds,final,events,post⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_pairlis_body_native_keyboard_cpu_events
#print axioms SlispCompiler.Correctness.fullCompile_pairlis_body_semantics_native_keyboard_cpu_events
