import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
import SlispCompiler.Correctness.FullImageNativeMoveAxGeneralQueue
import SlispCompiler.Correctness.FullImageNativeApplicationMiddleCpu
import SlispCompiler.Correctness.FullImageNativeSourceQuoteCpuBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The real compiler MOVAX at+49 constructs function argument and CALL334's
RAM-derived E8 queue; no immediate/next-opcode/CPU history input.
Loaded BIOS bytes follow the actual RAM frame.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_move_ax_keyboard_bios_events (queued : Bool) (world : SectorLisp.X86.BiosWorld)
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
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+49))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xb8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+49+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+49)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+52) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (site+49)%2=0 then [0xe8] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+52+(if (site+49)%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨bound,prefixLiteral,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond pre.nativeCode found
  have block : NativeSourceLiteralLoaded image before.bus.machine.arch (site+46) ([0x89,0xc6,0x58]++([0xb8]++wordBytes (pointerWord head))) := middle
  have moveLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (site+49) ([0xb8]++wordBytes (pointerWord head)) := by
    simpa [Nat.add_assoc] using block.append_right
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bytes : FullImageNativeMoveAxBytes before.bus.machine (site+49) (BitVec.ofNat 16 (pointerWord head)) := by
    refine ⟨?_,?_,?_⟩
    · rw [pre.codeSegment];simpa only [Nat.add_zero] using moveLiteral 0 0xb8 (by simp [wordBytes])
    · rw [pre.codeSegment]
      have byte := moveLiteral 1 (BitVec.ofNat 8 ((pointerWord head)%256)) (by simp [wordBytes])
      have low : BitVec.ofNat 8 ((pointerWord head)%256)=BusAccess.lowByte (BitVec.ofNat 16 (pointerWord head)) := by
        apply BitVec.eq_of_toNat_eq;simp only [BusAccess.lowByte,BitVec.toNat_ofNat];omega
      exact byte.trans low
    · rw [pre.codeSegment]
      have byte := moveLiteral 2 (BitVec.ofNat 8 ((pointerWord head)/256%256)) (by simp [wordBytes])
      have high : BitVec.ofNat 8 ((pointerWord head)/256%256)=BusAccess.highByte (BitVec.ofNat 16 (pointerWord head)) := by
        apply BitVec.eq_of_toNat_eq;simp only [BusAccess.highByte,BitVec.toNat_ofNat];omega
      exact byte.trans high
  obtain ⟨final,event,run,core,arch,common,finalData,prefetch,words,resumed⟩ :=
    fullImage_native_move_ax_execution queued profiles haltProfile waitProfile pre data bytes fixed (by omega) entry queue next oddQueued platform ready
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact fullImage_native_move_ax_bytes_cpu before.bus.machine (BitVec.ofNat 16 (pointerWord head)) bytes entry
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+52) := by
    rw [arch];change before.bus.machine.arch.ip+3=_;rw [entry]
    simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) (site+49) 3)
  have successor : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((site+49)+3)))=0xe8 := by
    rw [pre.codeSegment];simpa [Nat.add_assoc] using applyCall 0 0xe8 (by rfl)
  have natural := fullImage_native_move_ax_queue queued before.bus.machine (site+49) 0xe8 fixed (by omega) oddQueued successor
  have finalQueue : final.bus.machine.prefetch.bytes=(if (site+49)%2=0 then [0xe8] else []) := by rw [prefetch];exact natural.1
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+52+(if (site+49)%2=0 then 1 else 0)) := by
    rw [prefetch];simpa [Nat.add_assoc] using natural.2
  have di : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head := by rw [arch];cases head <;> rfl
  exact ⟨final,event,run,core,cpu,.cpu cpu (.zero _ world),ip,by rw [arch];rfl,di,by rw [arch];rfl,common,finalData,words,finalQueue,finalCursor,resumed,stub.memory_frame (by rw [arch];rfl),keyboard.memory_frame (by rw [arch];rfl)⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_move_ax_keyboard_bios_events
