import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullImageNativeSourceLoadBiosEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Compiler-derived actual CAR comparator follows the genuine PUSH/MOV/LOAD
run, preserving source/stack resources and the naturally fetched JNE opcode. -/
theorem fullCompile_native_source_cmp_bios_events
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
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader4 head before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+10) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=1 then [0x75] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+10+(if site%2=1 then 1 else 0)) := by
  obtain ⟨actual,reject,head,tail,cell,actualFound,rejectFound,base,bytes⟩ := fullCompile_nativeSourceCellRejectWindow compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have bound : site+18≤65536 := by
    have size := congrArg List.length bytes;simp [wordBytes,relativeBytes] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have bytes10 : (image.code.drop (site-image.layout.codeStart)).take 10=([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d]++wordBytes (pointerWord head)).map (BitVec.ofNat 8) := by
    simpa [List.take_take,wordBytes] using congrArg (fun b : List Byte => b.take 10) bytes
  obtain ⟨middle,prefixEvents,prefixRun,prefixCPU,prefixCore,prefixBios,prefixArch,prefixIP,prefixSI,prefixSP,prefixSaved,
      prefixCommon,prefixData,prefixWords,prefixQuiet,prefixBytes,prefixCursor⟩ :=
    fullCompile_native_source_push_mov_load_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
  have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [prefixCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have loaded := nativeSourceCellCmpLoaded_of_code base bytes10 prefixCommon.nativeCode
  have low : BusAccess.lowByte (BitVec.ofNat 16 (pointerWord head))=BitVec.ofNat 8 (pointerWord head%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.lowByte,BitVec.toNat_ofNat];omega
  have high : BusAccess.highByte (BitVec.ofNat 16 (pointerWord head))=BitVec.ofNat 8 (pointerWord head/256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.highByte,BitVec.toNat_ofNat];omega
  have cmpBytes : FullImageNativeCmpAxBytes middle.bus.machine (site+7) (BitVec.ofNat 16 (pointerWord head)) := by
    refine ⟨?_,?_,?_⟩
    all_goals rw [prefixCommon.codeSegment]
    · exact loaded 0 0x3d (by simp [nativeSourceCellCmpBytes])
    · rw [low];exact loaded 1 _ (by simp [nativeSourceCellCmpBytes,wordBytes])
    · rw [high]
      have byteMod : BitVec.ofNat 8 (pointerWord head/256%256)=BitVec.ofNat 8 (pointerWord head/256) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_mod]
      rw [← byteMod]
      exact loaded 2 _ (by simp [nativeSourceCellCmpBytes,wordBytes])
  let queued : Bool := decide (site%2=0)
  have cmpQueue : middle.bus.machine.prefetch.bytes=if queued then [0x3d] else [] := by rw [prefixBytes];simp [queued]
  have cmpCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+7)+(if queued then 1 else 0)) := by rw [prefixCursor];simp [queued]
  have oddQueued : queued=true → (site+7)%2=1 := by intro h;have even := of_decide_eq_true h;simp [Nat.add_mod,even]
  have middleReady : FullImageNativeEventReady middle middle := {prefixQuiet with inputs:=rfl}
  obtain ⟨final,cmpEvent,cmpRun,cmpCore,cmpArch,common,dataLoaded,cmpPrefetch,cmpWords,cmpQuiet⟩ :=
    fullImage_native_cmp_ax_execution queued profiles haltProfile waitProfile prefixCommon prefixData cmpBytes fixed (by omega)
      prefixIP cmpQueue cmpCursor oddQueued platform middleReady
  have cmpCPU : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch := by
    rw [cmpArch];exact nativeSourceCell_cmp_step_cpu loaded prefixCommon.codeSegment prefixIP
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans prefixCPU (.succ cmpCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans prefixCore (.succ cmpCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceHeader4 head before.bus.machine.arch := by rw [cmpArch,prefixArch];rfl
  have finalIP : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+10) := by
    rw [cmpArch];change middle.bus.machine.arch.ip+3=_;rw [prefixIP];exact BitVec.ofNat_add_ofNat (site+7) 3
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := by rw [cmpArch];exact prefixSI
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [cmpArch];exact prefixSP
  have savedFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by
    have sp : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := by rw [cmpArch];rfl
    rw [sp,cmpWords];exact prefixSaved
  have nextOpcode : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+7)+3)))=0x75 := by
    have branchLoaded := nativeSourceCellRejectBranchLoaded_of_code base bytes prefixCommon.nativeCode
    rw [prefixCommon.codeSegment];exact branchLoaded 0 0x75 (by simp [nativeSourceCellRejectBranchBytes])
  have natural := fullImage_native_cmp_ax_queue queued middle.bus.machine (site+7) 0x75 fixed (by omega) oddQueued nextOpcode
  have parity : ((site+7)%2=0) ↔ site%2=1 := by omega
  have finalBytes : final.bus.machine.prefetch.bytes=if site%2=1 then [0x75] else [] := by rw [cmpPrefetch,natural.1];simp only [parity]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+10+(if site%2=1 then 1 else 0)) := by rw [cmpPrefetch,natural.2];simp only [parity]
  exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans prefixRun (.next cmpRun (.refl _)),cpu,core,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,finalSI,finalSP,savedFinal,common,dataLoaded,
    fun offset above bounded => (cmpWords offset).trans (prefixWords offset above bounded),prefixQuiet.trans cmpQuiet,finalBytes,finalCursor⟩

end SlispCompiler.Correctness
