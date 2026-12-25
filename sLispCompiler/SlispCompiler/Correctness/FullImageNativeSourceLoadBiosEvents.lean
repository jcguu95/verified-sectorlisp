import SlispCompiler.Correctness.FullImageNativeRamMovQueue
import SlispCompiler.Correctness.FullImageNativeSourcePrefixBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceHeaderSourceGuard
import SlispCompiler.Correctness.FullImageConsCpuCertificates

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual compiled source-node PUSH/MOV/four-byte LOAD, including the RAM
operand word epoch, form one legal event/Core/CPU/BIOS execution. The next CMP
queue and saved SI/caller/source resources derive from the same execution. -/
theorem fullCompile_native_source_push_mov_load_bios_events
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
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader3 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+7) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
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
      prefixCommon,prefixData,prefixWords,prefixQuiet,prefixBytes,prefixCursor⟩ :=
    fullCompile_native_source_push_mov_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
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
  obtain ⟨final,loadEvent,loadRun,loadCore,loadCPU,loadArch,common,dataLoaded,loadPrefetch,loadWords,loadQuiet⟩ :=
    fullImage_native_ram_mov_execution queued profiles haltProfile waitProfile prefixCommon prefixData loadBytes fixed (by omega)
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
    arch,finalIP,finalSI,finalSP,savedFinal,common,dataLoaded,fun offset above bounded => (loadWords offset).trans (prefixWords offset above bounded),
    prefixQuiet.trans loadQuiet,finalBytes,finalCursor⟩

/-- The same constructed three-step event run reads the current semantic CAR,
which may differ from the compiler's original source head. -/
theorem fullCompile_native_source_current_car_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment currentHead currentTail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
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
      DataBytesLoaded image final.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [0x3d] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+7+(if site%2=0 then 1 else 0)) := by
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,si,sp,saved,common,loaded,words,quiet,bytes,cursor⟩ :=
    fullCompile_native_source_push_mov_load_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
  have current := fullCompile_native_source_header_current_guard (originalHead:=.atom 0) compiled pre covered cell word
  exact ⟨final,events,run,cpu,core,bios,arch,by rw [arch];exact current.1,common,loaded,saved,words,quiet,bytes,cursor⟩

end SlispCompiler.Correctness
