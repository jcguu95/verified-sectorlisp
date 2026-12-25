import SlispCompiler.Correctness.FullImageInternMovsbParseStart
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The whole real F3 A4 event trace refines the compiler's atomic CPU step.
No successful history is a premise. Aided by Muse Spark and Codex. -/
theorem fullImage_intern_movsb_event_execution (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageInternMovsbBytes before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xf3] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) (forward : before.bus.machine.arch.flags.direction=false) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary out) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch out.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch ∧
      out.bus.machine.arch=SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch ∧
      out.world=out.bus.machine.arch.memory ∧ out.inputs=before.inputs ∧
      out.bus.machine.prefetch=(fullImageInternMovsbConsumed queued before.bus.machine site).prefetch ∧
      out.bus.cycleActive=false ∧ out.bus.acknowledge=none ∧ out.phase=.boundary ∧
      out.bus={before.bus with machine:=(Retirement.finishData (.string .movs .byte) before.bus.machine
        {fullImageInternMovsbConsumed queued before.bus.machine site with arch:=out.bus.machine.arch} .completed profiles.trapSampling)} ∧
      out.previousReset=false := by
  obtain ⟨start,quiet⟩ := fullImage_intern_movsb_started queued profiles haltProfile waitProfile bytes fixed bound queue cursor oddQueued platform ready forward
  obtain ⟨out,events,trace,arch,world,inputs,prefetch,idle,ack,boundary,bus,previousReset⟩ :=
    fullImageGcRep_execution_count_control _ profiles haltProfile waitProfile platform quiet rfl rfl
  have actual : out.bus.machine.arch=SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch := by
    rw [SectorLisp.X86.execute_repMovsb]
    cases queued <;> by_cases even : site%2=0
    all_goals simpa only [fullImageInternMovsbStarted,RepeatControl.start,ExecutionData.beginInstruction,
      fullImageInternMovsbConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      SectorLisp.X86.repMovsbData,Bool.false_eq_true,even,ite_true,ite_false] using arch
  have actualWorld : out.world=out.bus.machine.arch.memory := by
    rw [actual,SectorLisp.X86.execute_repMovsb]
    cases queued <;> by_cases even : site%2=0
    all_goals simpa only [fullImageInternMovsbStarted,RepeatControl.start,ExecutionData.beginInstruction,
      fullImageInternMovsbConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      SectorLisp.X86.repMovsbData,SectorLisp.X86.setIp,Bool.false_eq_true,even,ite_true,ite_false] using world
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0xf3,0xa4] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry,BitVec.ofNat_add_ofNat site 0,BitVec.ofNat_add_ofNat site 1]
    simp only [Nat.add_zero,bytes.1,bytes.2];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0xf3,0xa4]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (.base (.base (.core .repMovsb))),2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch out.bus.machine.arch := by
    rw [actual];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch := by
    rw [actual];exact ⟨_,2,decoded,.base false _ _ _⟩
  have currentBus : out.bus={before.bus with machine:=(Retirement.finishData (.string .movs .byte) before.bus.machine
      {fullImageInternMovsbConsumed queued before.bus.machine site with arch:=out.bus.machine.arch} .completed profiles.trapSampling)} := by
    rw [bus]
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternMovsbStarted,fullImageInternMovsbConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> rfl
  have natural : out.bus.machine.prefetch=(fullImageInternMovsbConsumed queued before.bus.machine site).prefetch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simpa only [fullImageInternMovsbStarted,RepeatControl.start,ExecutionData.beginInstruction,
      fullImageInternMovsbConsumed,Bool.false_eq_true,even,ite_true,ite_false] using prefetch
  exact ⟨out,_,.next start trace,cpu,core,actual,actualWorld,inputs,natural,idle,ack,boundary,currentBus,previousReset⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_movsb_event_execution
