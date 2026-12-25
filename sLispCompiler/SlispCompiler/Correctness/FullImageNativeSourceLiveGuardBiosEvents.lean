import SlispCompiler.Correctness.FullImageNativeSourceGuardBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceLivePrefixBiosEvents

/- Actual compiler execution uses current semantic heap resources. Initial
loader data bytes are not a live invariant. Older conditional proofs and the
loader definition are preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_native_source_cmp_live_bios_events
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
      prefixCommon,prefixWords,prefixQuiet,prefixBytes,prefixCursor⟩ :=
    fullCompile_native_source_push_mov_load_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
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
  obtain ⟨final,cmpEvent,cmpRun,cmpCore,cmpArch,common,cmpMemory,cmpSegments,cmpPrefetch,cmpWords,cmpQuiet⟩ :=
    fullImage_native_cmp_ax_live_execution queued profiles haltProfile waitProfile prefixCommon cmpBytes fixed (by omega)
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
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,finalSI,finalSP,savedFinal,common,
    fun offset above bounded => (cmpWords offset).trans (prefixWords offset above bounded),prefixQuiet.trans cmpQuiet,finalBytes,finalCursor⟩


theorem fullCompile_native_source_jne_live_bios_events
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
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader5 head before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 12 else 15)) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then
        if site%2=1 then [0xe9] else [] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then
        BitVec.ofNat 16 (site+12+(if site%2=1 then 1 else 0)) else BitVec.ofNat 16 (site+15)) := by
  obtain ⟨head,tail,reject,cmp,cmpEvents,cell,rejectFound,cmpRun,cmpCPU,cmpCore,cmpBios,cmpArch,cmpIP,cmpSI,cmpSP,cmpSaved,
      cmpCommon,cmpWords,cmpQuiet,cmpBytes,cmpCursor⟩ :=
    fullCompile_native_source_cmp_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  obtain ⟨actual,actualReject,actualHead,actualTail,actualCell,actualFound,actualRejectFound,base,bytes⟩ := fullCompile_nativeSourceCellRejectWindow compiled node nodeBound
  have sameSite : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have sameReject : actualReject=reject := Except.ok.inj (actualRejectFound.symm.trans rejectFound)
  subst actualReject
  have pair := Option.some.inj (actualCell.symm.trans cell)
  have sameHead : actualHead=head := (Prod.mk.inj pair).1
  have sameTail : actualTail=tail := (Prod.mk.inj pair).2
  subst actualHead
  subst actualTail
  have bound : site+18≤65536 := by
    have size := congrArg List.length bytes;simp [wordBytes,relativeBytes] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : cmp.bus.machine.arch.segments .cs=0x2000 := by
    rw [cmpCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have loaded := nativeSourceCellRejectBranchLoaded_of_code base bytes cmpCommon.nativeCode
  have jneBytes : FullImageNativeJneBytes cmp.bus.machine (site+10) := by
    constructor <;> rw [cmpCommon.codeSegment]
    · exact loaded 0 0x75 (by simp [nativeSourceCellRejectBranchBytes])
    · exact loaded 1 3 (by simp [nativeSourceCellRejectBranchBytes])
  let queued : Bool := decide (site%2=1)
  have jneQueue : cmp.bus.machine.prefetch.bytes=if queued then [0x75] else [] := by rw [cmpBytes];simp [queued]
  have jneCursor : cmp.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+10)+(if queued then 1 else 0)) := by rw [cmpCursor];simp [queued]
  have oddQueued : queued=true → (site+10)%2=1 := by intro h;have odd := of_decide_eq_true h;simp [Nat.add_mod,odd]
  have cmpReady : FullImageNativeEventReady cmp cmp := {cmpQuiet with inputs:=rfl}
  obtain ⟨final,jneEvent,jneRun,jneCore,jneArch,common,jneMemory,jneSegments,jnePrefetch,jneWords,jneQuiet⟩ :=
    fullImage_native_jne_live_execution queued profiles haltProfile waitProfile cmpCommon jneBytes fixed (by omega)
      cmpIP jneQueue jneCursor oddQueued platform cmpReady
  have jneCPU : SectorLisp.X86.RuntimeCore.Step cmp.bus.machine.arch final.bus.machine.arch := by
    rw [jneArch];exact nativeSourceCell_rejectBranch_step_cpu loaded cmpCommon.codeSegment cmpIP
  have cpu : SectorLisp.X86.RuntimeCore.Steps 5 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans cmpCPU (.succ jneCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans cmpCore (.succ jneCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceHeader5 head before.bus.machine.arch := by rw [jneArch,cmpArch];rfl
  have archIntel : final.bus.machine.arch=fullImageNativeJneArch cmp.bus.machine.arch := jneArch.trans (fullImage_native_jne_arch _).symm
  have zero : cmp.bus.machine.arch.flags.zero=(nativeSourceHeader4 head before.bus.machine.arch).flags.zero := by rw [cmpArch]
  have taken : fullImageNativeJneTaken cmp.bus.machine.arch= !(nativeSourceHeader4 head before.bus.machine.arch).flags.zero := by
    change (!cmp.bus.machine.arch.flags.zero)=_;rw [zero]
  have targetIP : (fullImageNativeJneArch cmp.bus.machine.arch).ip=BitVec.ofNat 16 (site+(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 12 else 15)) := by
    rw [fullImage_native_jne_site_ip _ (site+10) cmpIP,zero]
    cases z : (nativeSourceHeader4 head before.bus.machine.arch).flags.zero <;> rfl
  have finalIP : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 12 else 15)) := by rw [archIntel];exact targetIP
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := by rw [archIntel];exact cmpSI
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [archIntel];exact cmpSP
  have savedFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by
    have sp : final.bus.machine.arch.regs .sp=cmp.bus.machine.arch.regs .sp := by rw [archIntel];rfl
    rw [sp,jneWords];exact cmpSaved
  have nextOpcode : cmp.bus.machine.arch.memory (SectorLisp.X86.physical (cmp.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+10)+2)))=0xe9 := by
    rw [cmpCommon.codeSegment];exact loaded 2 0xe9 (by simp [nativeSourceCellRejectBranchBytes])
  have natural := fullImage_native_jne_consumed_queue queued cmp.bus.machine (site+10) 0xe9 fixed (by omega) nextOpcode oddQueued
  have parity : ((site+10)%2=0) ↔ site%2≠1 := by omega
  have finalBytes : final.bus.machine.prefetch.bytes=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then if site%2=1 then [0xe9] else [] else []) := by
    rw [jnePrefetch]
    cases z : (nativeSourceHeader4 head before.bus.machine.arch).flags.zero
    · simp [taken,z]
    · by_cases odd : site%2=1
      · have even : (site+10)%2≠0 := by omega
        simp [taken,z,natural.1,odd,even]
      · have even : (site+10)%2=0 := by omega
        simp [taken,z,natural.1,odd,even]
  have finalCursor : final.bus.machine.prefetch.nextOffset=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then BitVec.ofNat 16 (site+12+(if site%2=1 then 1 else 0)) else BitVec.ofNat 16 (site+15)) := by
    rw [jnePrefetch]
    cases z : (nativeSourceHeader4 head before.bus.machine.arch).flags.zero
    · simp [taken,z,targetIP]
    · by_cases odd : site%2=1
      · have even : (site+10)%2≠0 := by omega
        simp [taken,z,natural.2,odd,even]
      · have even : (site+10)%2=0 := by omega
        simp [taken,z,natural.2,odd,even]
  exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans cmpRun (.next jneRun (.refl _)),cpu,core,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,finalSI,finalSP,savedFinal,common,
    fun offset above bounded => (jneWords offset).trans (cmpWords offset above bounded),cmpQuiet.trans jneQuiet,finalBytes,finalCursor⟩


theorem fullCompile_native_source_guard_live_bios_events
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
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeSourceHeader5 head before.bus.machine.arch)
        (BitVec.ofNat 16 (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then site+18 else reject)) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then site+18 else reject) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,jne,jneEvents,cell,rejectFound,jneRun,jneCPU,jneCore,jneBios,jneArch,jneIP,jneSI,jneSP,jneSaved,
      jneCommon,jneWords,jneQuiet,jneBytes,jneCursor⟩ :=
    fullCompile_native_source_jne_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  obtain ⟨actualHead,actualTail,actualReject,actualCell,actualRejectFound,bound,skip,rejected⟩ :=
    fullCompile_native_source_near_jumps_loaded compiled nodeBound jneCommon.nativeCode found
  have pair := Option.some.inj (actualCell.symm.trans cell)
  have sameHead : actualHead=head := (Prod.mk.inj pair).1
  have sameTail : actualTail=tail := (Prod.mk.inj pair).2
  have sameReject : actualReject=reject := Except.ok.inj (actualRejectFound.symm.trans rejectFound)
  subst actualHead
  subst actualTail
  subst actualReject
  let z : Bool := (nativeSourceHeader4 head before.bus.machine.arch).flags.zero
  let route : Bool := !z
  let queued : Bool := z && decide (site%2=1)
  have block : NativeGcRelativeJumpLoaded image jne.bus.machine.arch (site+(if route then 15 else 12))
      (if route then reject else site+18) := by
    cases zero : z
    · simpa [route,zero] using rejected
    · simpa [route,zero] using skip
  have jumpBound : site+(if route then 15 else 12)+3≤65536 := by
    cases choice : route <;> simp only [choice,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have jumpEntry : jne.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if route then 15 else 12)) := by
    rw [jneIP];cases zero : z <;> simp [route,z] at zero ⊢ <;> simp [zero]
  have jumpQueue : jne.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
    rw [jneBytes];by_cases odd : site%2=1 <;> cases zero : z <;> simp [queued,odd,z] at zero ⊢ <;> simp [zero]
  have jumpCursor : jne.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if route then 15 else 12)+(if queued then 1 else 0)) := by
    rw [jneCursor];by_cases odd : site%2=1 <;> cases zero : z <;> simp [route,queued,odd,z] at zero ⊢ <;> simp [zero]
  have oddQueued : queued=true → (site+(if route then 15 else 12))%2=1 := by
    intro h
    have parts : z=true ∧ site%2=1 := by simpa [queued] using h
    simp [route,parts.1,Nat.add_mod,parts.2]
  have fixed : jne.bus.machine.arch.segments .cs=0x2000 := by
    rw [jneCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have jneReady : FullImageNativeEventReady jne jne := {jneQuiet with inputs:=rfl}
  obtain ⟨final,events,run,core,ip,fresh,cursor,frame⟩ := fullImage_native_jump_event_execution queued profiles haltProfile waitProfile
    block jneCommon.codeSegment fixed jumpBound jumpEntry jumpQueue jumpCursor oddQueued jneReady.owner platform jneReady.world
    jneReady.running jneReady.noReset jneReady.previousReset jneReady.boundary jneReady.idle jneReady.acknowledge jneReady.decision
    jneReady.unlocked jneReady.noGrant jneReady.noNmi jneReady.noIntr jneReady.noTrap
  have jumpCPU := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu block jneCommon.codeSegment jumpBound jumpEntry) core
  have cpu : SectorLisp.X86.RuntimeCore.Steps 6 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans jneCPU jumpCPU
  have cores : SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch := fullImageGcArchitectureCore_steps_trans jneCore core
  have target : final.bus.machine.arch.ip=BitVec.ofNat 16 (if z then site+18 else reject) := by
    rw [ip];cases zero : z <;> simp [route,zero]
  have archFrame : final.bus.machine.arch=SectorLisp.X86.setIp jne.bus.machine.arch final.bus.machine.arch.ip := by
    cases f : final.bus.machine.arch
    cases j : jne.bus.machine.arch
    simp only [SectorLisp.X86.setIp,f,j]
    congr 1
    · simpa only [f,j] using frame.regs
    · simpa only [f,j] using frame.segments
    · simpa only [f,j] using frame.flags
    · simpa only [f,j] using frame.memory
  have arch : final.bus.machine.arch=SectorLisp.X86.setIp (nativeSourceHeader5 head before.bus.machine.arch)
      (BitVec.ofNat 16 (if z then site+18 else reject)) := by rw [archFrame,jneArch,target]
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := (congrFun frame.regs .si).trans jneSI
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := (congrFun frame.regs .sp).trans jneSP
  have savedFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := frame.returnWord.trans jneSaved
  have common := jneCommon.readonly_register_frame frame.memory frame.segments (congrFun frame.regs .cx) (congrFun frame.regs .bp)
    (congrFun frame.regs .sp) (congrFun frame.regs .bx) (congrFun frame.regs .dx) (congrArg (fun f => f.direction) frame.flags)
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs.trans jneQuiet.inputs,fresh,cursor,
      frame.owner.trans jneQuiet.owner,frame.running,(congrArg (fun x => x.reset) frame.inputs).trans jneReady.noReset,
      frame.reset.trans jneQuiet.previousReset,frame.phase.trans jneQuiet.boundary,frame.idle.trans jneQuiet.idle,
      frame.ack.trans jneQuiet.acknowledge,frame.unlocked,frame.nmi.trans jneQuiet.noNmi,
      (congrArg (fun x => x.intr) frame.inputs).trans jneReady.noIntr,
      (congrArg (fun f => f.trap) frame.flags).trans jneReady.noTrap,frame.grant,frame.decision⟩
  exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans jneRun run,cpu,cores,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,target,finalSI,finalSP,savedFinal,common,
    fun offset above bounded => (frame.stackWord offset).trans (jneWords offset above bounded),quiet⟩

/-- Current semantic CAR determines the same six-instruction run and both exits.
No equality to the original source head or successful comparison is assumed. -/
theorem fullCompile_native_source_current_guard_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then site+18 else reject) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr currentHead ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,ip,si,sp,saved,common,words,quiet⟩ :=
    fullCompile_native_source_guard_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  have guard := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  have target : final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then site+18 else reject) := by rw [ip,guard.2]
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr currentHead := by
    rw [arch]
    change (nativeSourceHeader5 head before.bus.machine.arch).regs .ax=_
    have same : nativeSourceHeader5 head before.bus.machine.arch=fullImageNativeJneArch (nativeSourceHeader4 head before.bus.machine.arch) :=
      (fullImage_native_jne_arch _).symm
    rw [same]
    exact guard.1
  exact ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,target,ax,si,sp,saved,common,words,quiet⟩


end SlispCompiler.Correctness
