import SlispCompiler.Correctness.FullImageRead22XchgFrames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Natural96 queue selects a real AX/SI exchange and leaves the true RET queue.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_xchg_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 22=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+14))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if target%2=0 then [] else [0x96])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeGetTokenExchange before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+15) ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0xc3] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+15+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  obtain ⟨bound,loaded⟩ := fullCompile_read22_nul_code compiled pre.nativeCode cs found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have route : ∃ final event,RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      final.bus.machine.arch=nativeGetTokenExchange before.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0xc3] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+15+(if target%2=0 then 1 else 0)) ∧ FullImageNativeEventReady before final := by
    by_cases even : target%2=0
    · have cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14) := by simpa only [even,ite_true,Nat.add_zero] using next
      have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x96 := by
        unfold fullImageRetCodeAddress;rw [cursor]
        simpa [Nat.add_assoc] using loaded 2 (0x96 : Byte) (by decide)
      have run := fullImage_xchg_si_fresh_event_step profiles haltProfile waitProfile
        (by simpa only [even,ite_true] using queue) opcode ready.owner platform ready.world ready.running
        ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
      have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
        unfold PrefetchBus.target;rw [cursor]
        change fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 (target+14))=true
        rw [fullImageCode_alignment before.bus.machine (target+14) fixed (by omega)]
        simp [Nat.add_mod,even]
      have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0xc3 := by
        unfold fullImageRetCodeWord fullImageRetCodeAddress;rw [cursor]
        exact (fullImageCode_word_bytes before.bus.machine (target+14) fixed (by omega)).2.trans
          (by simpa [Nat.add_assoc] using loaded 3 (0xc3 : Byte) (by decide))
      refine ⟨fullImageRead22XchgReturned false profiles before,_,run,fullImage_read22_xchg_arch false profiles before,?_,?_,
        fullImage_read22_xchg_ready false profiles before ready⟩
      · change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_
        simp only [fullImageRetFreshConsumed,aligned,high,even,ite_true]
      · change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=_
        simp only [fullImageRetFreshConsumed,aligned,even,ite_true,cursor]
        simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+14) 2
    · have run := fullImage_xchg_si_queued_event_step profiles haltProfile waitProfile
        (by simpa only [even,ite_false] using queue) platform ready.world ready.running ready.noReset
        ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
      refine ⟨fullImageRead22XchgReturned true profiles before,_,run,fullImage_read22_xchg_arch true profiles before,?_,?_,
        fullImage_read22_xchg_ready true profiles before ready⟩
      · change []=_;simp only [even,ite_false]
      · change before.bus.machine.prefetch.nextOffset=_
        simpa [even,Nat.add_assoc] using next
  obtain ⟨final,event,run,canonical,queueFinal,cursorFinal,readyFinal⟩ := route
  obtain ⟨actual,error,actualFound,_,base,_,window⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+14-image.layout.codeStart=target-image.layout.codeStart+14 := by omega
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    exact fullImage_literal_one_runtime_step (b0:=0x96) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,relative,Nat.add_assoc] using congrArg (fun bytes : List Byte => (bytes.drop 2).take 1) window)
      pre.nativeCode cs entry (by decide) (by intro tail;cases tail <;> rfl)
  have resources := pre.token_exchange compiled
  rw [fullImage_read22_xchg_bp_commute] at resources
  have tokenFinal : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    rw [canonical];exact ⟨tokenRep.bound,tokenRep.nonzero,tokenRep.bytes,tokenRep.terminator⟩
  refine ⟨final,event,run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),canonical,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,tokenFinal,?_,queueFinal,cursorFinal,readyFinal,?_⟩
  · rw [canonical];change before.bus.machine.arch.ip+1=_
    rw [entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+14) 1
  all_goals rw [canonical]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact resources
  · intro offset;rfl
  · exact keyboard.memory_frame (by rfl)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_xchg_cache_view_events
