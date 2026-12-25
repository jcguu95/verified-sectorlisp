import SlispCompiler.Correctness.FullImageCompileLabel5RoutesBiosEvents
import SlispCompiler.Correctness.FullImageLabel5TestBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual compiled TEST and complete JE/JNS/E9 routes share the SAME event/Core
history and preserve original source/callers with a fresh runtime destination. -/
theorem fullCompile_label5_execution_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 5=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ equalTarget notSignTarget,
      lookupLabel image.labels (Full.rawLabel 468)=.ok equalTarget ∧
      lookupLabel image.labels (Full.rawLabel 374)=.ok notSignTarget ∧
      lookupLabel image.labels (Full.rawLabel 415)=.ok 415 ∧
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps ((1+fullImageLabel5RouteCount (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch))) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (1+fullImageLabel5RouteCount (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch)) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch)
        (BitVec.ofNat 16 (fullImageLabel5RouteTarget equalTarget notSignTarget (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch))) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨target,equalTarget,notSignTarget,label,equalFound,notSignFound,runtimeFound,lower,equalCode,notSignCode⟩ := fullCompile_nativeLabel5RouteCode compiled
  have same : target=site := by rw [found] at label;exact (Except.ok.inj label).symm
  subst target
  have code := nativeLabel5RouteLoaded_of_code lower
    (by simpa only [nativeLabel5EqualRouteBytes] using equalCode)
    (by simpa only [nativeLabel5NotSignRouteBytes] using notSignCode) pre.nativeCode
  have length := congrArg List.length notSignCode
  simp [relativeBytes,wordBytes] at length
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : site+21≤65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))=0x74 := by
    rw [pre.codeSegment];exact code.equal 2 0x74 (by simp [nativeLabel5EqualRouteBytes])
  obtain ⟨middle,event,testRun,testCore,testBios,testArch,common,dataMiddle,prefetch,words,testReady⟩ :=
    fullCompile_label5_test_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre data found entry queue next platform ready
  have middleIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+2) := by
    rw [testArch]
    change before.bus.machine.arch.ip+2=BitVec.ofNat 16 (site+2)
    rw [entry];exact BitVec.ofNat_add_ofNat site 2
  obtain ⟨bytes,cursor⟩ := fullImage_native_branch_consumed_queue false before.bus.machine site 0x74 fixed (by omega) nextByte
    (by intro impossible;cases impossible)
  have consumed : fullImageNativeTestAxConsumed false before.bus.machine site=fullImageNativeBranchConsumed false before.bus.machine site := rfl
  let queued : Bool := decide ((site+2)%2=1)
  have odd : queued=true → (site+2)%2=1 := of_decide_eq_true
  have middleQueue : middle.bus.machine.prefetch.bytes=if queued then [0x74] else [] := by
    rw [prefetch,consumed,bytes];by_cases even : site%2=0
    · have e2 : (site+2)%2=0 := by omega
      simp [queued,even,e2]
    · have o2 : (site+2)%2=1 := by omega
      simp [queued,even,o2]
  have middleNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+2)+(if queued then 1 else 0)) := by
    rw [prefetch,consumed,cursor];by_cases even : site%2=0
    · have e2 : (site+2)%2=0 := by omega
      simp [queued,even,e2]
    · have o2 : (site+2)%2=1 := by omega
      simp [queued,even,o2]
  have middleReady : FullImageNativeEventReady middle middle := {testReady with inputs:=rfl}
  obtain ⟨equalTarget2,notSignTarget2,equalFound2,notSignFound2,runtimeFound2,final,events,routeRun,routeCore,routeBios,routeArch,finalCommon,finalData,finalWords,quiet⟩ :=
    fullCompile_label5_routes_bios_events biosWorld queued profiles haltProfile waitProfile common dataMiddle compiled found middleIP middleQueue middleNext odd platform middleReady
  have core := fullImageGcArchitectureCore_steps_trans (.succ testCore (.zero _)) routeCore
  rw [testArch] at core
  have bios := SectorLisp.X86.bios_execution_append testBios routeBios
  rw [testArch] at bios
  have arch := routeArch
  rw [testArch] at arch
  have completeReady := testReady.trans quiet.toNativeReady
  exact ⟨equalTarget2,notSignTarget2,equalFound2,notSignFound2,runtimeFound2,final,_,
    RunControl.steps_trans (.next testRun (.refl _)) routeRun,core,bios,arch,finalCommon,finalData,
    fun offset => (finalWords offset).trans (words offset),completeReady.fresh quiet.queue quiet.cursor⟩

end SlispCompiler.Correctness
