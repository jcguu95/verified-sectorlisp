import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
import SlispCompiler.Correctness.FullImageNativeMovSiAxQueue
import SlispCompiler.Correctness.FullImageNativeMovSiAxLiveExecution
import SlispCompiler.Correctness.FullImageNativeApplicationMiddleCpu
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual compiled MOV SI,AX at+46 derives the real POP AX successor.
Loaded BIOS bytes follow the actual RAM frame.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_mov_si_ax_keyboard_bios_events (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {head tail localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+46))
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+46))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+48) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (site+46)%2=1 then [0x58] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+48+(if (site+46)%2=1 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨bound,first,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond pre.nativeCode found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bytes : FullImageNativeMovSiAxBytes before.bus.machine (site+46) := by
    constructor
    · rw [pre.codeSegment];simpa only [Nat.add_zero] using middle 0 0x89 (by simp [wordBytes])
    · rw [pre.codeSegment];exact middle 1 0xc6 (by simp [wordBytes])
  obtain ⟨final,event,run,core,arch,common,memory,segments,prefetch,words,resumed⟩ :=
    fullImage_native_mov_si_ax_live_execution false profiles haltProfile waitProfile pre bytes fixed (by omega) entry queue
      (by simpa using next) (by simp) platform ready
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact fullImage_native_mov_si_ax_bytes_cpu before.bus.machine bytes entry
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+48) := by
    rw [arch];change before.bus.machine.arch.ip+2=_;rw [entry]
    simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) (site+46) 2)
  have successor : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+46)+2)))=0x58 := by
    rw [pre.codeSegment];exact middle 2 0x58 (by simp [wordBytes])
  have natural := fullImage_native_mov_si_ax_queue false before.bus.machine (site+46) 0x58 fixed (by omega) (by simp) successor
  have finalQueue : final.bus.machine.prefetch.bytes=(if (site+46)%2=1 then [0x58] else []) := by rw [prefetch];exact natural.1
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+48+(if (site+46)%2=1 then 1 else 0)) := by
    rw [prefetch];simpa [Nat.add_assoc] using natural.2
  have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  exact ⟨final,event,run,cpu,.cpu cpu (.zero _ world),ip,by rw [arch];rfl,by rw [arch];rfl,
    common,finalData,words,finalQueue,finalCursor,resumed,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_mov_si_ax_keyboard_bios_events
