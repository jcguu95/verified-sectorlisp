import SlispCompiler.Correctness.FullImageCompileLabel5RoutesBiosEvents
import SlispCompiler.Correctness.FullImageLabel5RoutesLiveBiosEvents

/- Current heap/caller execution interfaces. Original conditional proofs and
the loader snapshot remain unchanged. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_label5_routes_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (queued : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 5=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+2))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x74] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+2)+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+2)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ equalTarget notSignTarget,
      lookupLabel image.labels (Full.rawLabel 468)=.ok equalTarget ∧
      lookupLabel image.labels (Full.rawLabel 374)=.ok notSignTarget ∧
      lookupLabel image.labels (Full.rawLabel 415)=.ok 415 ∧
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageLabel5RouteCount before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (fullImageLabel5RouteCount before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch
        (BitVec.ofNat 16 (fullImageLabel5RouteTarget equalTarget notSignTarget before.bus.machine.arch)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨target,equalTarget,notSignTarget,label,equalFound,notSignFound,runtimeFound,lower,equalCode,notSignCode⟩ := fullCompile_nativeLabel5RouteCode compiled
  have same : target=site := by rw [found] at label;exact (Except.ok.inj label).symm
  subst target
  have loaded := nativeLabel5RouteLoaded_of_code lower
    (by simpa only [nativeLabel5EqualRouteBytes] using equalCode)
    (by simpa only [nativeLabel5NotSignRouteBytes] using notSignCode) pre.nativeCode
  have length := congrArg List.length notSignCode
  simp only [List.length_take,List.length_drop,List.length_map,List.length_append,List.length_cons,List.length_nil] at length
  have lengthRelative (value base : Nat) : (relativeBytes value base).length=2 := by simp [relativeBytes,wordBytes]
  rw [lengthRelative,lengthRelative] at length
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : site+21≤65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  exact ⟨equalTarget,notSignTarget,equalFound,notSignFound,runtimeFound,
    fullImage_label5_routes_live_bios_events biosWorld queued profiles haltProfile waitProfile pre  loaded pre.codeSegment fixed bound entry queue next oddQueued platform ready⟩

end SlispCompiler.Correctness
