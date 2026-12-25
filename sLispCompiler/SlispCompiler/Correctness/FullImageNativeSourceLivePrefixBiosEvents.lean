import SlispCompiler.Correctness.FullImageNativeSourceLoadBiosEvents
import SlispCompiler.Correctness.FullImageNativeMovSiAxLiveExecution
import SlispCompiler.Correctness.FullImageNativeLiveReadControl

/- Actual compiler execution uses current semantic heap resources. Initial
loader data bytes are not a live invariant. Older conditional proofs and the
loader definition are preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_native_source_push_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceCellAfterPush before.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
      final.bus.machine.prefetch.nextOffset=(fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset := by
  obtain ⟨actual,actualFound,base,bytes⟩ := fullCompile_nativeSourceCellPushMovCode compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have loaded := nativeSourceCellPushLoaded_of_code base
    (by simpa [List.take_take] using congrArg (fun b : List Byte => b.take 1) bytes) pre.nativeCode
  have fetched := fetch_nativeSourceCellPush loaded pre.codeSegment entry
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x56 := by
    simpa [fullImageRetCodeAddress,next,pre.codeSegment,entry,NativeSourceCellPushLoaded] using loaded
  let final := fullImageFreshPushSiReturned profiles before
  have run := fullImage_fresh_push_si_event_step profiles haltProfile waitProfile queue opcode ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have arch : final.bus.machine.arch=nativeSourceCellAfterPush before.bus.machine.arch := rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact nativeSourceCell_push_step_cpu loaded pre.codeSegment entry
  have core := fullImage_fresh_push_si_returned_core profiles before next opcode
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] :=
    .cpu cpu (.zero _ world)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment :=
    fullImage_register_push_resources .si (by decide) compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [number];have := pre.room.lower;omega,
      by rw [number];have := pre.room.upper;omega⟩
  have control := fullImage_fresh_push_si_returned_control profiles before
  have frame := fullImage_fresh_push_si_returned_frame profiles before
  have quiet : FullImageNativeEventReady before final :=
    ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
      control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
      control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
      (congrArg (fun f => f.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
      fullImage_fresh_push_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_fresh_push_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,run,cpu,core,bios,arch,fullImage_register_push_saved .si (by decide) _,common,
    fun offset above bounded => fullImage_register_push_caller_word .si (by decide) ss lower pre.room.upper above bounded,quiet,frame.1,frame.2.1⟩

theorem fullCompile_native_source_push_mov_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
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
  obtain ⟨pushed,pushEvent,pushRun,pushCPU,pushCore,pushBios,pushArch,saved,pushCommon,pushWords,pushQuiet,pushBytes,pushCursor⟩ :=
    fullCompile_native_source_push_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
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
  obtain ⟨final,moveEvent,moveRun,moveCore,moveArch,common,moveMemory,moveSegments,movePrefetch,moveWords,moveQuiet⟩ :=
    fullImage_native_mov_si_ax_live_execution queued profiles haltProfile waitProfile pushCommon moveBytes fixedPush (by omega)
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
    arch,finalIP,finalSI,finalSP,savedFinal,common,fun offset above bounded => (moveWords offset).trans (pushWords offset above bounded),
    pushQuiet.trans moveQuiet,finalBytes,finalCursor⟩


theorem fullCompile_native_source_push_mov_load_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader3 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+7) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [0x3d] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+7+(if site%2=0 then 1 else 0)) := by
  obtain ⟨actual,head,tail,cell,actualFound,base,bytes⟩ := fullCompile_nativeSourceCellFirstCmpWindow compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have bound : site+10≤65536 := by
    have size := congrArg List.length bytes;simp [wordBytes] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have bytes7 : (image.code.drop (site-image.layout.codeStart)).take 7=[0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8) := by
    simpa [List.take_take,wordBytes] using congrArg (fun b : List Byte => b.take 7) bytes
  obtain ⟨middle,prefixEvents,prefixRun,prefixCPU,prefixCore,prefixBios,prefixArch,prefixIP,prefixSI,prefixSP,prefixSaved,
      prefixCommon,prefixWords,prefixQuiet,prefixBytes,prefixCursor⟩ :=
    fullCompile_native_source_push_mov_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [prefixCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have loaded := nativeSourceCellLoadLoaded_of_code base bytes7 prefixCommon.nativeCode
  have loadBytes : FullImageNativeRamMovBytes .sourceCar middle.bus.machine (site+3) := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals rw [prefixCommon.codeSegment]
    · exact loaded 0 0x8b (by decide)
    · exact loaded 1 0x84 (by decide)
    · exact loaded 2 0 (by decide)
    · exact loaded 3 0 (by decide)
  let queued : Bool := decide (site%2=0)
  have loadQueue : middle.bus.machine.prefetch.bytes=if queued then [0x8b] else [] := by rw [prefixBytes];simp [queued]
  have loadCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+3)+(if queued then 1 else 0)) := by
    rw [prefixCursor];simp [queued]
  have oddQueued : queued=true → (site+3)%2=1 := by intro h;have even := of_decide_eq_true h;simp [Nat.add_mod,even]
  have middleReady : FullImageNativeEventReady middle middle := {prefixQuiet with inputs:=rfl}
  obtain ⟨final,loadEvent,loadRun,loadCore,loadCPU,loadArch,common,loadMemory,loadSegments,loadPrefetch,loadWords,loadQuiet⟩ :=
    fullImage_native_ram_mov_live_execution queued profiles haltProfile waitProfile prefixCommon loadBytes fixed (by omega)
      prefixIP loadQueue loadCursor oddQueued platform middleReady
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans prefixCPU (.succ loadCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans prefixCore (.succ loadCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceHeader3 before.bus.machine.arch := by rw [loadArch,prefixArch];rfl
  have finalIP : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+7) := by
    rw [loadArch];change middle.bus.machine.arch.ip+4=_;rw [prefixIP];exact BitVec.ofNat_add_ofNat (site+3) 4
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := by rw [arch];rfl
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [arch];rfl
  have savedFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by
    have sp : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := by rw [loadArch];rfl
    rw [sp,loadWords];exact prefixSaved
  have nextOpcode : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+3)+4)))=0x3d := by
    have cmpLoaded := nativeSourceCellCmpLoaded_of_code base bytes prefixCommon.nativeCode
    rw [prefixCommon.codeSegment];exact cmpLoaded 0 0x3d (by simp [nativeSourceCellCmpBytes])
  have natural := fullImage_native_four_queue queued middle.bus.machine (site+3) 0x3d fixed (by omega) oddQueued nextOpcode
  have parity : ((site+3)%2=1) ↔ site%2=0 := by omega
  have finalBytes : final.bus.machine.prefetch.bytes=if site%2=0 then [0x3d] else [] := by
    rw [loadPrefetch,natural.1];simp only [parity]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+7+(if site%2=0 then 1 else 0)) := by
    rw [loadPrefetch,natural.2];simp only [parity]
  exact ⟨final,_,RunControl.steps_trans prefixRun (.next loadRun (.refl _)),cpu,core,SectorLisp.X86.bios_execution_base_steps cpu world,
    arch,finalIP,finalSI,finalSP,savedFinal,common,fun offset above bounded => (loadWords offset).trans (prefixWords offset above bounded),
    prefixQuiet.trans loadQuiet,finalBytes,finalCursor⟩

/-- The same constructed three-step event run reads the current semantic CAR,
which may differ from the compiler's original source head. -/
theorem fullCompile_native_source_current_car_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment currentHead currentTail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader3 before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr currentHead ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [0x3d] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+7+(if site%2=0 then 1 else 0)) := by
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,si,sp,saved,common,words,quiet,bytes,cursor⟩ :=
    fullCompile_native_source_push_mov_load_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  have current := fullCompile_native_source_header_current_guard (originalHead:=.atom 0) compiled pre covered cell word
  exact ⟨final,events,run,cpu,core,bios,arch,by rw [arch];exact current.1,common,saved,words,quiet,bytes,cursor⟩


end SlispCompiler.Correctness
