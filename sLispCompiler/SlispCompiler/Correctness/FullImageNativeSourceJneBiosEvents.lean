import SlispCompiler.Correctness.FullImageNativeJneQueue
import SlispCompiler.Correctness.FullImageNativeSourceCmpBiosEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Both actual source-header JNE outcomes follow the compiled comparator.
Taken paths flush prefetch; fallthrough retains only an actual RAM E9 opcode.
No successful guard or preselected queue is supplied. -/
theorem fullCompile_native_source_jne_bios_events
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
      SectorLisp.X86.RuntimeCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceHeader5 head before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then 12 else 15)) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then
        if site%2=1 then [0xe9] else [] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then
        BitVec.ofNat 16 (site+12+(if site%2=1 then 1 else 0)) else BitVec.ofNat 16 (site+15)) := by
  obtain ⟨head,tail,reject,cmp,cmpEvents,cell,rejectFound,cmpRun,cmpCPU,cmpCore,cmpBios,cmpArch,cmpIP,cmpSI,cmpSP,cmpSaved,
      cmpCommon,cmpData,cmpWords,cmpQuiet,cmpBytes,cmpCursor⟩ :=
    fullCompile_native_source_cmp_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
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
  obtain ⟨final,jneEvent,jneRun,jneCore,jneArch,common,dataLoaded,jnePrefetch,jneWords,jneQuiet⟩ :=
    fullImage_native_jne_execution queued profiles haltProfile waitProfile cmpCommon cmpData jneBytes fixed (by omega)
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
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,finalSI,finalSP,savedFinal,common,dataLoaded,
    fun offset above bounded => (jneWords offset).trans (cmpWords offset above bounded),cmpQuiet.trans jneQuiet,finalBytes,finalCursor⟩

end SlispCompiler.Correctness
