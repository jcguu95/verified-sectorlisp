import SlispCompiler.Correctness.FullImagePairlisRoundKeyboardCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Genuine induction over the original source PairlisCount preserves firmware
and recovers the same original reserve after every actual allocation round.
Aided by Muse Spark and Codex. -/
theorem fullCompile_pairlis_finite_uniform_keyboard_cpu_events {text : String} {image : Image}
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (fullImagePairlisInstructionCount rounds) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result ∧
      final.bus.machine.arch.ip=404 ∧ final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  induction run generalizing semantic before with
  | nil source arguments localEnvironment =>
    obtain ⟨events,steps,core,same,common,frame,ip,words,resumed⟩ :=
      fullCompile_pairlis_dispatch2_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry platform quiet
    let final := fullImagePairlisDispatch2Returned auxiliary profiles before
    have zero : before.bus.machine.arch.regs .di=0 := by simpa [SectorLisp.X86.encodePtr] using parameterWord
    have projected : AssemblyConcrete.runtimePairlis semantic source=semantic := by rw [← sourceEq];rfl
    have finalCommon : FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic source) final.bus.machine.arch limit baseReserve localEnvironment := by
      rw [projected];simpa only [Nat.mul_zero,Nat.zero_add] using common
    have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [frame.memory];exact data i byte member
    exact ⟨final,events,steps,core,finalCommon,by simpa only [zero,↓reduceIte] using ip,finalCommon.environmentWord,
      congrFun frame.registers .sp,fun offset _ _ => words offset,finalData,resumed,stub.memory_frame frame.memory,keyboard.memory_frame frame.memory⟩
  | @binding source out parameters arguments localEnvironment p ps q qs result rounds parameterCell argumentCell tail ih =>
    have frontier := AssemblyLisp.pairlis_count_frontier tail
    have currentCapacity : semantic.eval.data.next+2<8192 := by rw [sourceEq];change out.next=source.next+2+2*rounds at frontier;omega
    obtain ⟨middle,roundEvents,roundRun,roundCore,roundCommon,roundIp,roundAx,roundDi,roundSi,roundSp,roundWords,roundData,roundQuiet,roundStub,roundKeyboard⟩ :=
      fullCompile_pairlis_round41_uniform_keyboard_cpu_events
        auxiliary profiles haltProfile waitProfile compiled pre stub keyboard entry
        (by rw [sourceEq];exact parameterCell) (by rw [sourceEq];exact argumentCell) parameterWord argumentWord data
        nativeReserve currentCapacity (by rw [sourceEq];exact staticBound) platform quiet
    let updated := AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment
    have updatedEq : updated.eval.data=Lisp.alloc (Lisp.alloc source p q) (.cell source.next) localEnvironment := by
      change Lisp.alloc (Lisp.alloc semantic.eval.data p q) (.cell semantic.eval.data.next) localEnvironment=_
      rw [sourceEq]
    obtain ⟨final,tailEvents,tailRun,tailCore,tailCommon,tailIp,tailDx,tailSp,tailWords,tailData,tailQuiet,tailStub,tailKeyboard⟩ :=
      ih (semantic := updated) (before := middle) updatedEq (by simpa only [updated,sourceEq] using roundCommon) roundStub roundKeyboard roundIp roundDi roundSi roundData capacity
        (by change image.initialHeap.size≤source.next+2;omega) {roundQuiet with inputs := rfl}
    have projected : AssemblyConcrete.runtimePairlis updated out=AssemblyConcrete.runtimePairlis semantic out := rfl
    have finalCommon : FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result := by
      rw [← projected];exact tailCommon
    have core : SectorLisp.X86.RuntimeCore.Steps (fullImagePairlisInstructionCount (rounds+1)) before.bus.machine.arch final.bus.machine.arch := by
      have combined := fullImageConsCpu_steps_trans roundCore tailCore
      simpa only [fullImagePairlisInstructionCount,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using combined
    exact ⟨final,_,RunControl.steps_trans roundRun tailRun,core,finalCommon,tailIp,tailDx,tailSp.trans roundSp,
      fun offset above bounded => (tailWords offset (by rw [roundSp];exact above) bounded).trans (roundWords offset above bounded),
      tailData,{tailQuiet with inputs := tailQuiet.inputs.trans roundQuiet.inputs},tailStub,tailKeyboard⟩

/-- The original finite Pairlis semantics supplies its count; the caller
needs only the fixed resource and final heap capacity premises. -/

theorem fullCompile_pairlis_semantics_uniform_keyboard_cpu_events {text : String} {image : Image}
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rounds, ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (fullImagePairlisInstructionCount rounds) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result ∧
      final.bus.machine.arch.ip=404 ∧ final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics run
  obtain ⟨final,events,post⟩ := fullCompile_pairlis_finite_uniform_keyboard_cpu_events counted auxiliary profiles haltProfile waitProfile
    compiled sourceEq pre stub keyboard entry parameterWord argumentWord data nativeReserve capacity staticBound platform quiet
  exact ⟨rounds,final,events,post⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_pairlis_finite_uniform_keyboard_cpu_events
#print axioms SlispCompiler.Correctness.fullCompile_pairlis_semantics_uniform_keyboard_cpu_events
