import SlispCompiler.Correctness.FullImagePrintNativeTestBiosEvents
import SlispCompiler.Correctness.FullImageExecutionControlFrame
import SlispCompiler.Correctness.FullImageNativeTestSiExecutionResources

/- Actual PRINT execution with no fixed DX role. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_native_test_bios_events_execution_resources
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels 10=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestSiInstruction 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) ∧
      final.bus.machine.arch.flags.sign=decide (32768≤(before.bus.machine.arch.regs .si).toNat) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x78]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if (target+12)%2=0 then 14 else 15)) := by
  obtain ⟨bound,loaded⟩ := fullCompile_print_native_test_code compiled pre.nativeCode pre.codeSegment found
  have byte (i : Nat) (inside : i<4) :
      before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
        (BitVec.ofNat 16 (target+12+i)))=([0x85,0xf6,0x78,3].map (BitVec.ofNat 8))[i] :=
    loaded i _ (List.getElem?_eq_getElem inside)
  have bytes : FullImageNativeTestSiBytes before.bus.machine (target+12) := by
    exact ⟨by simpa using byte 0 (by decide),by simpa [Nat.add_assoc] using byte 1 (by decide)⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,dataFinal,prefetch,words,ready⟩ :=
    fullImage_native_test_si_execution_execution_resources (auxiliary:=auxiliary) false profiles haltProfile waitProfile
      pre data bytes fixed (by omega) entry quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    fullImage_native_cpu_step_restrict (fullImage_native_test_si_returned_cpu false profiles (target+12) auxiliary before bytes entry) core
  have add2 (n : Nat) : (BitVec.ofNat 16 n : Word)+2=BitVec.ofNat 16 (n+2) := BitVec.ofNat_add_ofNat n 2
  have add1 (n : Nat) : (BitVec.ofNat 16 n : Word)+1=BitVec.ofNat 16 (n+1) := BitVec.ofNat_add_ofNat n 1
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) := by
    rw [arch]
    change before.bus.machine.arch.ip+2=BitVec.ofNat 16 (target+14)
    rw [entry,add2]
  have sign := (congrArg (fun state : ArchitecturalState => state.flags.sign) arch).trans (fullImage_test_si_sign auxiliary before.bus.machine.arch)
  have pair := fullImageCode_word_bytes before.bus.machine (target+13) fixed (by omega)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+13)))=0x78 := by
    have memory := byte 2 (by decide)
    simpa [Nat.add_assoc] using pair.2.trans memory
  have queues : final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x78]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if (target+12)%2=0 then 14 else 15)) := by
    rw [prefetch]
    by_cases even : (target+12)%2=0
    · simp only [fullImageNativeTestSiConsumed,Bool.false_eq_true,ite_false,even,ite_true,fullImageFreshTwoConsumed]
      exact ⟨True.intro,(add2 (target+12)).trans (congrArg (BitVec.ofNat 16) (by omega))⟩
    · simp only [fullImageNativeTestSiConsumed,Bool.false_eq_true,ite_false,even]
      change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine ((BitVec.ofNat 16 (target+12) : Word)+1))]=[0x78] ∧
        (BitVec.ofNat 16 (target+12) : Word)+1+2=BitVec.ofNat 16 (target+15)
      have address : (BitVec.ofNat 16 (target+12) : Word)+1=BitVec.ofNat 16 (target+13) := by
        exact (add1 (target+12)).trans (congrArg (BitVec.ofNat 16) (by omega))
      rw [address,high]
      exact ⟨rfl,(add2 (target+13)).trans (congrArg (BitVec.ofNat 16) (by omega))⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),arch,ip,sign,by rw [arch];rfl,
    common,dataFinal,words,ready,queues.1,queues.2⟩


end SlispCompiler.Correctness
