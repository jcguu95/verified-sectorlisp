import SlispCompiler.Correctness.FullImageNativeSourceLiveGuardBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceCdrGuardCpu
import SlispCompiler.Correctness.FullImageNativeSourceHeaderTotalCpuBios
import SlispCompiler.Correctness.FullImageNativeSourceHeaderCurrentGuards

/- Actual compiler execution uses current semantic heap resources. Initial
loader data bytes are not a live invariant. Older conditional proofs and the
loader definition are preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_native_source_cdr_cmp_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+18))
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceCdr2 tail before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+25) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [0x75] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+25+(if site%2=0 then 1 else 0)) := by
  obtain ⟨head,tail,reject,cell,rejectFound,bound,cmpLoaded,branchLoaded⟩ :=
    fullCompile_native_source_cdr_guard_loaded compiled nodeBound pre.nativeCode found
  obtain ⟨lh,lt,lc,lb,loadLoaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have loadBytes : FullImageNativeRamMovBytes .sourceCdr before.bus.machine (site+18) := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals rw [pre.codeSegment]
    · exact loadLoaded 0 0x8b (by decide)
    · exact loadLoaded 1 0x84 (by decide)
    · exact loadLoaded 2 2 (by decide)
    · exact loadLoaded 3 0 (by decide)
  obtain ⟨middle,loadEvent,loadRun,loadCore,loadCPU,loadArch,loadCommon,loadMemory,loadSegments,loadPrefetch,loadWords,loadQuiet⟩ :=
    fullImage_native_ram_mov_live_execution false profiles haltProfile waitProfile pre loadBytes fixed (by omega)
      entry (by simpa using queue) (by rw [next,entry];rfl) (by simp) platform ready
  have loadIP : middle.bus.machine.arch.ip=BitVec.ofNat 16 (site+22) := by
    rw [loadArch];change before.bus.machine.arch.ip+4=_;rw [entry];exact BitVec.ofNat_add_ofNat (site+18) 4
  have loadSI : middle.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := by rw [loadArch];rfl
  have loadSP : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [loadArch];rfl
  have nextCmp : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+18)+4)))=0x3d := by
    rw [pre.codeSegment];exact cmpLoaded 0 0x3d (by simp [nativeSourceCellCmpBytes])
  have naturalLoad := fullImage_native_four_queue false before.bus.machine (site+18) 0x3d fixed (by omega) (by simp) nextCmp
  have parityLoad : ((site+18)%2=1) ↔ site%2=1 := by omega
  let queued : Bool := decide (site%2=1)
  have cmpQueue : middle.bus.machine.prefetch.bytes=if queued then [0x3d] else [] := by rw [loadPrefetch,naturalLoad.1];simp [queued,parityLoad]
  have cmpCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+22)+(if queued then 1 else 0)) := by
    rw [loadPrefetch,naturalLoad.2];simp [queued,parityLoad]
  have oddQueued : queued=true → (site+22)%2=1 := by intro h;have odd:=of_decide_eq_true h;simp [Nat.add_mod,odd]
  have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [loadCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨ah,actualTail,ar,ac,af,ab,actualCmp,actualBranch⟩ := fullCompile_native_source_cdr_guard_loaded compiled nodeBound loadCommon.nativeCode found
  have pair := Option.some.inj (ac.symm.trans cell)
  have tails : actualTail=tail := (Prod.mk.inj pair).2
  subst actualTail
  have low : BusAccess.lowByte (BitVec.ofNat 16 (pointerWord tail))=BitVec.ofNat 8 (pointerWord tail%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.lowByte,BitVec.toNat_ofNat];omega
  have high : BusAccess.highByte (BitVec.ofNat 16 (pointerWord tail))=BitVec.ofNat 8 (pointerWord tail/256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.highByte,BitVec.toNat_ofNat];omega
  have cmpBytes : FullImageNativeCmpAxBytes middle.bus.machine (site+22) (BitVec.ofNat 16 (pointerWord tail)) := by
    refine ⟨?_,?_,?_⟩
    all_goals rw [loadCommon.codeSegment]
    · exact actualCmp 0 0x3d (by simp [nativeSourceCellCmpBytes])
    · rw [low];exact actualCmp 1 _ (by simp [nativeSourceCellCmpBytes,wordBytes])
    · rw [high]
      have byteMod : BitVec.ofNat 8 (pointerWord tail/256%256)=BitVec.ofNat 8 (pointerWord tail/256) := by
        apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat,Nat.mod_mod]
      rw [← byteMod];exact actualCmp 2 _ (by simp [nativeSourceCellCmpBytes,wordBytes])
  have middleReady : FullImageNativeEventReady middle middle := {loadQuiet with inputs:=rfl}
  obtain ⟨final,cmpEvent,cmpRun,cmpCore,cmpArch,common,cmpMemory,cmpSegments,cmpPrefetch,cmpWords,cmpQuiet⟩ :=
    fullImage_native_cmp_ax_live_execution queued profiles haltProfile waitProfile loadCommon cmpBytes middleFixed (by omega)
      loadIP cmpQueue cmpCursor oddQueued platform middleReady
  have cmpCPU : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch := by
    rw [cmpArch];exact nativeSourceCell_cmp_step_cpu actualCmp loadCommon.codeSegment (by simpa [Nat.add_assoc] using loadIP)
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ loadCPU (.succ cmpCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ loadCore (.succ cmpCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceCdr2 tail before.bus.machine.arch := by rw [cmpArch,loadArch];rfl
  have finalIP : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+25) := by rw [cmpArch];change middle.bus.machine.arch.ip+3=_;rw [loadIP];exact BitVec.ofNat_add_ofNat (site+22) 3
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := by rw [cmpArch];exact loadSI
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [cmpArch];exact loadSP
  have nextJne : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+22)+3)))=0x75 := by
    rw [loadCommon.codeSegment];exact actualBranch 0 0x75 (by simp [nativeSourceCellRejectBranchBytes])
  have natural := fullImage_native_cmp_ax_queue queued middle.bus.machine (site+22) 0x75 middleFixed (by omega) oddQueued nextJne
  have parity : ((site+22)%2=0) ↔ site%2=0 := by omega
  have finalBytes : final.bus.machine.prefetch.bytes=if site%2=0 then [0x75] else [] := by rw [cmpPrefetch,natural.1];simp only [parity]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+25+(if site%2=0 then 1 else 0)) := by rw [cmpPrefetch,natural.2];simp only [parity]
  exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans (.next loadRun (.refl _)) (.next cmpRun (.refl _)),cpu,core,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,finalSI,finalSP,common,
    fun offset => (cmpWords offset).trans (loadWords offset),loadQuiet.trans cmpQuiet,finalBytes,finalCursor⟩

/-- Both actual CDR JNE outcomes follow the compiler LOAD/CMP run and
derive the next E9 queue from genuine RAM/retirement. -/
theorem fullCompile_native_source_cdr_jne_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+18))
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceCdr3 tail before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then 27 else 30)) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then
        if site%2=0 then [0xe9] else [] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then
        BitVec.ofNat 16 (site+27+(if site%2=0 then 1 else 0)) else BitVec.ofNat 16 (site+30)) := by
  obtain ⟨head,tail,reject,cmp,cmpEvents,cell,rejectFound,cmpRun,cmpCPU,cmpCore,cmpBios,cmpArch,cmpIP,cmpSI,cmpSP,
      cmpCommon,cmpWords,cmpQuiet,cmpBytes,cmpCursor⟩ :=
    fullCompile_native_source_cdr_cmp_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre found entry queue next platform ready
  obtain ⟨actualHead,actualTail,actualReject,actualCell,actualRejectFound,bound,actualCmp,loaded⟩ :=
    fullCompile_native_source_cdr_guard_loaded compiled nodeBound cmpCommon.nativeCode found
  have sameReject : actualReject=reject := Except.ok.inj (actualRejectFound.symm.trans rejectFound)
  subst actualReject
  have pair := Option.some.inj (actualCell.symm.trans cell)
  have sameHead : actualHead=head := (Prod.mk.inj pair).1
  have sameTail : actualTail=tail := (Prod.mk.inj pair).2
  subst actualHead
  subst actualTail
  have fixed : cmp.bus.machine.arch.segments .cs=0x2000 := by
    rw [cmpCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have jneBytes : FullImageNativeJneBytes cmp.bus.machine (site+25) := by
    constructor <;> rw [cmpCommon.codeSegment]
    · exact loaded 0 0x75 (by simp [nativeSourceCellRejectBranchBytes])
    · exact loaded 1 3 (by simp [nativeSourceCellRejectBranchBytes])
  let queued : Bool := decide (site%2=0)
  have jneQueue : cmp.bus.machine.prefetch.bytes=if queued then [0x75] else [] := by rw [cmpBytes];simp [queued]
  have jneCursor : cmp.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((site+25)+(if queued then 1 else 0)) := by rw [cmpCursor];simp [queued]
  have oddQueued : queued=true → (site+25)%2=1 := by intro h;have even := of_decide_eq_true h;simp [Nat.add_mod,even]
  have cmpReady : FullImageNativeEventReady cmp cmp := {cmpQuiet with inputs:=rfl}
  obtain ⟨final,jneEvent,jneRun,jneCore,jneArch,common,jneMemory,jneSegments,jnePrefetch,jneWords,jneQuiet⟩ :=
    fullImage_native_jne_live_execution queued profiles haltProfile waitProfile cmpCommon jneBytes fixed (by omega)
      cmpIP jneQueue jneCursor oddQueued platform cmpReady
  have jneCPU : SectorLisp.X86.RuntimeCore.Step cmp.bus.machine.arch final.bus.machine.arch := by
    rw [jneArch];exact nativeSourceCell_rejectBranch_step_cpu loaded cmpCommon.codeSegment (by simpa [Nat.add_assoc] using cmpIP)
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans cmpCPU (.succ jneCPU (.zero _))
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans cmpCore (.succ jneCore (.zero _))
  have arch : final.bus.machine.arch=nativeSourceCdr3 tail before.bus.machine.arch := by rw [jneArch,cmpArch];rfl
  have archIntel : final.bus.machine.arch=fullImageNativeJneArch cmp.bus.machine.arch := jneArch.trans (fullImage_native_jne_arch _).symm
  have zero : cmp.bus.machine.arch.flags.zero=(nativeSourceCdr2 tail before.bus.machine.arch).flags.zero := by rw [cmpArch]
  have taken : fullImageNativeJneTaken cmp.bus.machine.arch= !(nativeSourceCdr2 tail before.bus.machine.arch).flags.zero := by
    change (!cmp.bus.machine.arch.flags.zero)=_;rw [zero]
  have targetIP : (fullImageNativeJneArch cmp.bus.machine.arch).ip=BitVec.ofNat 16 (site+(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then 27 else 30)) := by
    rw [fullImage_native_jne_site_ip _ (site+25) cmpIP,zero]
    cases z : (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero <;> rfl
  have finalIP : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then 27 else 30)) := by rw [archIntel];exact targetIP
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := by rw [archIntel];exact cmpSI
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [archIntel];exact cmpSP
  have nextOpcode : cmp.bus.machine.arch.memory (SectorLisp.X86.physical (cmp.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+25)+2)))=0xe9 := by
    rw [cmpCommon.codeSegment];exact loaded 2 0xe9 (by simp [nativeSourceCellRejectBranchBytes])
  have natural := fullImage_native_jne_consumed_queue queued cmp.bus.machine (site+25) 0xe9 fixed (by omega) nextOpcode oddQueued
  have parity : ((site+25)%2=0) ↔ site%2≠0 := by omega
  have finalBytes : final.bus.machine.prefetch.bytes=(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then if site%2=0 then [0xe9] else [] else []) := by
    rw [jnePrefetch]
    cases z : (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero
    · simp [taken,z]
    · by_cases odd : site%2=0
      · have even : (site+25)%2≠0 := by omega
        simp [taken,z,natural.1,odd,even]
      · have even : (site+25)%2=0 := by omega
        simp [taken,z,natural.1,odd,even]
  have finalCursor : final.bus.machine.prefetch.nextOffset=(if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then BitVec.ofNat 16 (site+27+(if site%2=0 then 1 else 0)) else BitVec.ofNat 16 (site+30)) := by
    rw [jnePrefetch]
    cases z : (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero
    · simp [taken,z,targetIP]
    · by_cases odd : site%2=0
      · have even : (site+25)%2≠0 := by omega
        simp [taken,z,natural.2,odd,even]
      · have even : (site+25)%2=0 := by omega
        simp [taken,z,natural.2,odd,even]
  exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans cmpRun (.next jneRun (.refl _)),cpu,core,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,finalSI,finalSP,common,
    fun offset => (jneWords offset).trans (cmpWords offset),cmpQuiet.trans jneQuiet,finalBytes,finalCursor⟩

/-- The actual four CDR LOAD/CMP/JNE/E9 instructions reach BOTH compiled
exits through the same legal event/Core/CPU/BIOS run and fresh target. -/
theorem fullCompile_native_source_cdr_guard_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+18))
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceCdr4 tail site reject before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero then site+33 else reject) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,jne,jneEvents,cell,rejectFound,jneRun,jneCPU,jneCore,jneBios,jneArch,jneIP,jneSI,jneSP,
      jneCommon,jneWords,jneQuiet,jneBytes,jneCursor⟩ :=
    fullCompile_native_source_cdr_jne_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre found entry queue next platform ready
  obtain ⟨actualHead,actualTail,actualReject,actualCell,actualRejectFound,bound,actualCmp,loadedBranch⟩ :=
    fullCompile_native_source_cdr_guard_loaded compiled nodeBound jneCommon.nativeCode found
  have pair := Option.some.inj (actualCell.symm.trans cell)
  have sameHead : actualHead=head := (Prod.mk.inj pair).1
  have sameTail : actualTail=tail := (Prod.mk.inj pair).2
  have sameReject : actualReject=reject := Except.ok.inj (actualRejectFound.symm.trans rejectFound)
  subst actualHead
  subst actualTail
  subst actualReject
  have skip := nativeSourceHeader_skip_loaded loadedBranch
  have rejected := nativeSourceHeader_reject_loaded loadedBranch
  let z : Bool := (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero
  let route : Bool := !z
  let queued : Bool := z && decide (site%2=0)
  have block : NativeGcRelativeJumpLoaded image jne.bus.machine.arch (site+(if route then 30 else 27))
      (if route then reject else site+33) := by
    cases zero : z
    · simpa [route,zero,Nat.add_assoc] using rejected
    · simpa [route,zero,Nat.add_assoc] using skip
  have jumpBound : site+(if route then 30 else 27)+3≤65536 := by
    cases choice : route <;> simp only [choice,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have jumpEntry : jne.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if route then 30 else 27)) := by
    rw [jneIP];cases zero : z <;> simp [route,z] at zero ⊢ <;> simp [zero]
  have jumpQueue : jne.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
    rw [jneBytes];by_cases odd : site%2=0 <;> cases zero : z <;> simp [queued,odd,z] at zero ⊢ <;> simp [zero]
  have jumpCursor : jne.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if route then 30 else 27)+(if queued then 1 else 0)) := by
    rw [jneCursor];by_cases odd : site%2=0 <;> cases zero : z <;> simp [route,queued,odd,z] at zero ⊢ <;> simp [zero]
  have oddQueued : queued=true → (site+(if route then 30 else 27))%2=1 := by
    intro h
    have parts : z=true ∧ site%2=0 := by simpa [queued] using h
    simp [route,parts.1,Nat.add_mod,parts.2]
  have fixed : jne.bus.machine.arch.segments .cs=0x2000 := by
    rw [jneCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have jneReady : FullImageNativeEventReady jne jne := {jneQuiet with inputs:=rfl}
  obtain ⟨final,events,run,core,ip,fresh,cursor,frame⟩ := fullImage_native_jump_event_execution queued profiles haltProfile waitProfile
    block jneCommon.codeSegment fixed jumpBound jumpEntry jumpQueue jumpCursor oddQueued jneReady.owner platform jneReady.world
    jneReady.running jneReady.noReset jneReady.previousReset jneReady.boundary jneReady.idle jneReady.acknowledge jneReady.decision
    jneReady.unlocked jneReady.noGrant jneReady.noNmi jneReady.noIntr jneReady.noTrap
  have jumpCPU := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu block jneCommon.codeSegment jumpBound jumpEntry) core
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans jneCPU jumpCPU
  have cores : SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch := fullImageGcArchitectureCore_steps_trans jneCore core
  have target : final.bus.machine.arch.ip=BitVec.ofNat 16 (if z then site+33 else reject) := by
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
  have arch : final.bus.machine.arch=SectorLisp.X86.setIp (nativeSourceCdr3 tail before.bus.machine.arch)
      (BitVec.ofNat 16 (if z then site+33 else reject)) := by rw [archFrame,jneArch,target]
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := (congrFun frame.regs .si).trans jneSI
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := (congrFun frame.regs .sp).trans jneSP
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
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,target,finalSI,finalSP,common,
    fun offset => (frame.stackWord offset).trans (jneWords offset),quiet⟩

/-- Both source-field checks compose into one actual six-or-ten-instruction
event/Core/CPU/BIOS run. The real saved SI and caller resources are retained. -/
theorem fullCompile_native_source_fields_live_bios_events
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
      SectorLisp.X86.RuntimeCore.Steps (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 10 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 10 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 10 else 6) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then
        nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site before.bus.machine.arch)
        else SectorLisp.X86.setIp (nativeSourceHeader5 head before.bus.machine.arch) (BitVec.ofNat 16 reject)) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero &&
        nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then site+33 else reject) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,car,carEvents,cell,rejectFound,carRun,carCPU,carCore,carBios,carArch,carIP,carSI,carSP,carSaved,
      carCommon,carWords,carQuiet⟩ :=
    fullCompile_native_source_guard_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  cases first : (nativeSourceHeader4 head before.bus.machine.arch).flags.zero
  · simp only [first,Bool.false_eq_true,ite_false] at carArch carIP
    exact ⟨head,tail,reject,car,carEvents,cell,rejectFound,carRun,
      by simpa only [first,Bool.false_eq_true,ite_false] using carCPU,
      by simpa only [first,Bool.false_eq_true,ite_false] using carCore,
      by simpa only [first,Bool.false_eq_true,ite_false] using carBios,
      by simpa only [first,Bool.false_eq_true,ite_false] using carArch,
      by simpa only [first,Bool.false_and,Bool.false_eq_true,ite_false] using carIP,
      carSI,carSP,carSaved,carCommon,carWords,carQuiet⟩
  · have started : car.bus.machine.arch=nativeSourceHeaderSecondStart head site before.bus.machine.arch := by
      simpa only [first,ite_true,nativeSourceHeaderSecondStart] using carArch
    have carEntry : car.bus.machine.arch.ip=BitVec.ofNat 16 (site+18) := by simpa only [first,ite_true] using carIP
    obtain ⟨ah,actualTail,ar,cdr,cdrEvents,ac,af,cdrRun,cdrCPU,cdrCore,cdrBios,cdrArch,cdrIP,cdrSI,cdrSP,cdrCommon,cdrWords,cdrQuiet⟩ :=
      fullCompile_native_source_cdr_guard_live_bios_events world profiles haltProfile waitProfile compiled nodeBound carCommon found carEntry
        carQuiet.queue carQuiet.cursor platform {carQuiet.toNativeReady with inputs:=rfl}
    have pair := Option.some.inj (ac.symm.trans cell)
    have sameHead : ah=head := (Prod.mk.inj pair).1
    have sameTail : actualTail=tail := (Prod.mk.inj pair).2
    have sameReject : ar=reject := Except.ok.inj (af.symm.trans rejectFound)
    subst ah
    subst actualTail
    subst ar
    have cpu : SectorLisp.X86.RuntimeCore.Steps 10 before.bus.machine.arch cdr.bus.machine.arch := fullImageConsCpu_steps_trans carCPU cdrCPU
    have core : SectorLisp.X86.ArchitectureCore.Steps 10 before.bus.machine.arch cdr.bus.machine.arch := fullImageGcArchitectureCore_steps_trans carCore cdrCore
    have arch : cdr.bus.machine.arch=nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site before.bus.machine.arch) := by rw [cdrArch,started]
    have ip : cdr.bus.machine.arch.ip=BitVec.ofNat 16 (if nativeSourceHeaderSecondZero head tail site before.bus.machine.arch then site+33 else reject) := by
      rw [cdrIP,started];rfl
    have saved : SectorLisp.X86.loadWord cdr.bus.machine.arch .ss (cdr.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by rw [cdrSP,cdrWords];exact carSaved
    have quiet : FullImageGcRecursiveEventQuiet before cdr := {cdrQuiet with inputs:=cdrQuiet.inputs.trans carQuiet.inputs}
    exact ⟨head,tail,reject,cdr,_,cell,rejectFound,RunControl.steps_trans carRun cdrRun,
      by simpa only [first,ite_true] using cpu,by simpa only [first,ite_true] using core,
      by simpa only [first,ite_true] using SectorLisp.X86.bios_execution_base_steps cpu world,
      by simpa only [first,ite_true] using arch,by simpa only [first,Bool.true_and] using ip,
      cdrSI.trans carSI,cdrSP.trans carSP,saved,cdrCommon,
      fun offset above bounded => (cdrWords offset).trans (carWords offset above bounded),quiet⟩

/-- The same actual CDR run reads current semantic CDR and chooses both exits
without equality to the compiler's original tail or any successful guard. -/
theorem fullCompile_native_source_cdr_current_guard_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+18))
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceCdr4 tail site reject before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then site+33 else reject) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr currentTail ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next currentTail ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,ip,si,sp,common,words,quiet⟩ :=
    fullCompile_native_source_cdr_guard_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre found entry queue next platform ready
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : (nativeSourceCdr1 before.bus.machine.arch).regs .ax=SectorLisp.X86.encodePtr currentTail := by
    simpa [nativeSourceCdr1,nativeSourceCdrLoadInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
      SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,
      SectorLisp.X86.effectiveOffset,SectorLisp.X86.setReg,SectorLisp.X86.setIp,word,SectorLisp.X86.loadWord] using fields.2.2
  have guard : (nativeSourceCdr2 tail before.bus.machine.arch).flags.zero=
      ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) := by
    change (SectorLisp.X86.aluFlags .cmp ((nativeSourceCdr1 before.bus.machine.arch).regs .ax)
      (BitVec.ofNat 16 (pointerWord tail)) (nativeSourceCdr1 before.bus.machine.arch).flags).zero=_
    rw [value];simp only [SectorLisp.X86.aluFlags,SectorLisp.X86.aluResult]
  have target : final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then site+33 else reject) := by rw [ip,guard]
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr currentTail := by
    rw [arch]
    change (nativeSourceCdr3 tail before.bus.machine.arch).regs .ax=_
    have same : nativeSourceCdr3 tail before.bus.machine.arch=fullImageNativeJneArch (nativeSourceCdr2 tail before.bus.machine.arch) :=
      (fullImage_native_jne_arch _).symm
    rw [same];exact value
  exact ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,target,ax,fields.1.2,si,sp,common,words,quiet⟩

/-- The actual current semantic CAR and CDR select the SAME legal composed
six-or-ten-instruction run, allowing either field to differ from static source. -/
theorem fullCompile_native_source_fields_current_live_bios_events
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
      SectorLisp.X86.RuntimeCore.Steps (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 10 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 10 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 10 else 6) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) &&
        ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then site+33 else reject) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,ip,si,sp,saved,common,words,quiet⟩ :=
    fullCompile_native_source_fields_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered found entry queue next platform ready
  have car := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  have cdr := fullCompile_native_source_current_cdr_guard (head:=head) (tail:=tail) (site:=site) compiled pre covered cell word
  rw [car.2] at cpu core bios
  rw [car.2,cdr] at ip
  exact ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,ip,si,sp,saved,common,words,quiet⟩


end SlispCompiler.Correctness
