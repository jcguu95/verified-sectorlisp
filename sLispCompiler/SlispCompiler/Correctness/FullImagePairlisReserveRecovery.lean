import SlispCompiler.Correctness.FullImagePairlisRound41Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The real round restores SP and allocation leaves atomic fields unchanged.
Thus its original room is recovered after the two CALL/store charges. -/
theorem FullImageCallPre.recover_pairlis_room {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before out : ArchitecturalState} {limit reserve childReserve : Nat} {localEnvironment p q newEnvironment : Ptr}
    (original : FullImageCallPre image semantic before limit reserve localEnvironment)
    (post : FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
      out limit childReserve newEnvironment) (stack : out.regs .sp=before.regs .sp) :
    FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
      out limit reserve newEnvironment := by
  have room : SectorLisp.X86.RuntimeStackRoom (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
      out limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [stack];exact original.room.lower
    · rw [stack];exact original.room.upper
    · rw [stack];exact original.room.spare
    · intro symbol car cdr found;rw [stack];exact original.room.atomic symbol car cdr found
  exact ⟨post.representation,room,post.nativeCode,post.runtimeWrites,post.patchedRuntime,post.codeSegment,post.dataSegment,
    post.stackSegment,post.extraSegment,post.bx,post.direction,post.environmentWord,post.environmentBound⟩

/-- A fixed reserve suffices for all rounds, because actual SP is restored. -/
theorem fullCompile_pairlis_round41_uniform_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤reserve)
    (capacity : semantic.eval.data.next+2<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 41 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
        final.bus.machine.arch limit reserve (.cell (semantic.eval.data.next+1)) ∧
      final.bus.machine.arch.ip=344 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr ps ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,steps,core,common,ip,ax,di,si,sp,words,loaded,resumed⟩ :=
    fullCompile_pairlis_round41_events (firstReserve := reserve-4) (secondReserve := reserve-6)
      auxiliary profiles haltProfile waitProfile compiled pre entry (by omega) (by omega) parameterCell argumentCell parameterWord argumentWord data
      (by omega) (by omega) capacity staticBound platform quiet
  exact ⟨final,events,steps,core,pre.recover_pairlis_room common sp,ip,ax,di,si,sp,words,loaded,resumed⟩

end SlispCompiler.Correctness
