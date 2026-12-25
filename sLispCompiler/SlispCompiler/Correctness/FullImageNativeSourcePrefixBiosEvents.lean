import SlispCompiler.Correctness.FullImageNativeMovSiAxQueue
import SlispCompiler.Correctness.FullImageNativeSourcePushBiosEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- A real PUSH refill supplies the following native MOV opcode. Its queue
and cursor follow from the entry address and actual RAM, not a chosen history. -/
theorem fullImage_native_source_push_queue (machine : Machine) (site : Nat)
    (fixed : machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+1)))=0x89) :
    (fullImageRetFreshConsumed machine).prefetch.bytes=(if site%2=0 then [0x89] else []) ∧
    (fullImageRetFreshConsumed machine).prefetch.nextOffset=
      BitVec.ofNat 16 (site+1+(if site%2=0 then 1 else 0)) := by
  have alignment : (PrefetchBus.target machine).aligned=decide (site%2=0) := by
    rw [PrefetchBus.target,next]
    exact fullImageCode_alignment machine site fixed (by omega)
  have high : BusAccess.highByte (fullImageRetCodeWord machine)=0x89 := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,next]
    exact (fullImageCode_word_bytes machine site fixed bound).2.trans nextByte
  by_cases even : site%2=0
  · simp only [fullImageRetFreshConsumed,alignment,even,decide_true,ite_true,high,next]
    constructor
    · first | rfl | trivial
    · exact BitVec.ofNat_add_ofNat site 2
  · simp only [fullImageRetFreshConsumed,alignment,even,decide_false,ite_false,next,Nat.add_zero]
    constructor
    · first | rfl | trivial
    · exact BitVec.ofNat_add_ofNat site 1

/-- Complete compiler-derived PUSH SI/MOV SI,AX event prefix. Stack storage,
source/resources, CPU/Core/BIOS successors and both real prefetch alignments
share one endpoint, ready for the actual four-byte native LOAD. -/
theorem fullCompile_native_source_push_mov_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+3) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [0x8b] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  obtain ⟨actual,actualFound,base,bytes⟩ := fullCompile_nativeSourceCellLoadWindow compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have bound : site+7≤65536 := by
    have size := congrArg List.length bytes;simp at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have bytes3 : (image.code.drop (site-image.layout.codeStart)).take 3=[0x56,0x89,0xc6].map (BitVec.ofNat 8) := by
    simpa [List.take_take] using congrArg (fun b : List Byte => b.take 3) bytes
  have movBefore := nativeSourceCellMovLoaded_of_code base bytes3 pre.nativeCode
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have movByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+1)))=0x89 := by
    rw [pre.codeSegment];simpa only [Nat.add_zero] using movBefore 0 0x89 (by decide)
  have naturalPush := fullImage_native_source_push_queue before.bus.machine site fixed (by omega) (next.trans entry) movByte
  obtain ⟨pushed,pushEvent,pushRun,pushCPU,pushCore,pushBios,pushArch,saved,pushCommon,pushData,pushWords,pushQuiet,pushBytes,pushCursor⟩ :=
    fullCompile_native_source_push_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
  have pushIP : pushed.bus.machine.arch.ip=BitVec.ofNat 16 (site+1) := by
    rw [pushArch];change before.bus.machine.arch.ip+1=_;rw [entry];exact BitVec.ofNat_add_ofNat site 1
  have fixedPush : pushed.bus.machine.arch.segments .cs=0x2000 := by rw [pushArch];exact fixed
  have movLoaded := nativeSourceCellMovLoaded_of_code base bytes3 pushCommon.nativeCode
  have moveBytes : FullImageNativeMovSiAxBytes pushed.bus.machine (site+1) := by
    constructor
    · rw [pushCommon.codeSegment];simpa only [Nat.add_zero] using movLoaded 0 0x89 (by decide)
    · rw [pushCommon.codeSegment];exact movLoaded 1 0xc6 (by decide)
  let queued : Bool := decide (site%2=0)
  have moveQueue : pushed.bus.machine.prefetch.bytes=if queued then [0x89] else [] := by rw [pushBytes,naturalPush.1];simp [queued]
  have moveCursor : pushed.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+1)+(if queued then 1 else 0)) := by
    rw [pushCursor,naturalPush.2];simp [queued,Nat.add_assoc]
  have oddQueued : queued=true → (site+1)%2=1 := by intro h;have even := of_decide_eq_true h;simp [Nat.add_mod,even]
  have pushReady : FullImageNativeEventReady pushed pushed := {pushQuiet with inputs:=rfl}
  obtain ⟨final,moveEvent,moveRun,moveCore,moveArch,common,loaded,movePrefetch,moveWords,moveQuiet⟩ :=
    fullImage_native_mov_si_ax_execution queued profiles haltProfile waitProfile pushCommon pushData moveBytes fixedPush (by omega)
      pushIP moveQueue moveCursor oddQueued platform pushReady
  have moveCPU : SectorLisp.X86.RuntimeCore.Step pushed.bus.machine.arch final.bus.machine.arch := by
    rw [moveArch];exact nativeSourceCell_mov_step_cpu movLoaded pushCommon.codeSegment pushIP
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ pushCPU (.succ moveCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ pushCore (.succ moveCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceHeader2 before.bus.machine.arch := by rw [moveArch,pushArch];rfl
  have finalIP : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+3) := by rw [moveArch];change pushed.bus.machine.arch.ip+2=_;rw [pushIP];exact BitVec.ofNat_add_ofNat (site+1) 2
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := by rw [arch];rfl
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [arch];rfl
  have nextOpcode : pushed.bus.machine.arch.memory (SectorLisp.X86.physical (pushed.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+1)+2)))=0x8b := by
    have code := nativeSourceCellLoadLoaded_of_code base bytes pushCommon.nativeCode
    rw [pushCommon.codeSegment];exact code 0 0x8b (by decide)
  have naturalMove := fullImage_native_mov_si_ax_queue queued pushed.bus.machine (site+1) 0x8b fixedPush (by omega) oddQueued nextOpcode
  have parity : ((site+1)%2=1) ↔ site%2=0 := by omega
  have finalBytes : final.bus.machine.prefetch.bytes=if site%2=0 then [0x8b] else [] := by
    rw [movePrefetch,naturalMove.1];simp only [parity]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
    rw [movePrefetch,naturalMove.2];simp only [parity]
  have savedFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by
    have sp : final.bus.machine.arch.regs .sp=pushed.bus.machine.arch.regs .sp := by rw [moveArch];rfl
    rw [sp,moveWords];exact saved
  exact ⟨final,_,.next pushRun (.next moveRun (.refl _)),cpu,core,SectorLisp.X86.bios_execution_base_steps cpu world,
    arch,finalIP,finalSI,finalSP,savedFinal,common,loaded,fun offset above bounded => (moveWords offset).trans (pushWords offset above bounded),
    pushQuiet.trans moveQuiet,finalBytes,finalCursor⟩

end SlispCompiler.Correctness
