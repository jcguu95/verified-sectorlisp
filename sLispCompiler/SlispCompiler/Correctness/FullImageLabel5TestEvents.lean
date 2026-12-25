import SlispCompiler.Correctness.FullImageNativeTestAxFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual compiled label5 reads both TEST bytes from native RAM, at either
alignment. Its untouched natural queue retains the following byte when odd. -/
theorem fullCompile_label5_test_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve target : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 5=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageNativeTestAxConsumed false before.bus.machine target).prefetch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨site,label,lower,code⟩ := fullCompile_nativeLabel5TestCode compiled
  have same : site=target := by rw [found] at label;exact (Except.ok.inj label).symm
  subst site
  have length := congrArg List.length code
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at length
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+2≤65536 := by omega
  have loaded := nativeLabel5TestLoaded_of_code lower (by simpa only [nativeLabel5TestBytes] using code) pre.nativeCode
  have bytes : FullImageNativeTestAxBytes before.bus.machine target := by
    constructor
    · rw [pre.codeSegment];exact loaded 0 0x85 (by simp [nativeLabel5TestBytes])
    · rw [pre.codeSegment];exact loaded 1 0xc0 (by simp [nativeLabel5TestBytes])
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  exact fullImage_native_test_ax_execution (auxiliary := auxiliary) false profiles haltProfile waitProfile pre data bytes fixed bound entry queue next
    (by intro impossible;cases impossible) platform ready

/-- Exact next fetch cursor and byte remain visible; no queue flush is invented
at this nonbranching instruction. -/
theorem fullImage_native_test_ax_fresh_queue (machine : Machine) (target : Nat) :
    (fullImageNativeTestAxConsumed false machine target).prefetch=
      if target%2=0 then {bytes:=[],nextOffset:=BitVec.ofNat 16 (target+2)}
      else { bytes := [BusAccess.highByte (fullImageFreshTripleWord machine ((BitVec.ofNat 16 target : Word)+1))], nextOffset := BitVec.ofNat 16 (target+3)} := by
  by_cases even : target%2=0
  · simp only [fullImageNativeTestAxConsumed,Bool.false_eq_true,ite_false,even,ite_true,fullImageFreshTwoConsumed]
    congr 1
    exact BitVec.ofNat_add_ofNat target 2
  · simp only [fullImageNativeTestAxConsumed,Bool.false_eq_true,ite_false,even,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
    congr 1
    rw [BitVec.add_assoc]
    change (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 3=BitVec.ofNat 16 (target+3)
    exact BitVec.ofNat_add_ofNat target 3

end SlispCompiler.Correctness
