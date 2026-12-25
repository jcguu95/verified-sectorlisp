import SlispCompiler.Correctness.FullImageNativeSourceJneBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceNearJumpBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceHeaderSourceGuard

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual compiled six-instruction CAR guard, including both genuine E9 targets.
The run starts fresh and derives all intermediate RAM responses and queues. -/
theorem fullCompile_native_source_guard_bios_events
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
      SectorLisp.X86.RuntimeCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeSourceHeader5 head before.bus.machine.arch)
        (BitVec.ofNat 16 (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then site+18 else reject)) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if (nativeSourceHeader4 head before.bus.machine.arch).flags.zero then site+18 else reject) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,jne,jneEvents,cell,rejectFound,jneRun,jneCPU,jneCore,jneBios,jneArch,jneIP,jneSI,jneSP,jneSaved,
      jneCommon,jneData,jneWords,jneQuiet,jneBytes,jneCursor⟩ :=
    fullCompile_native_source_jne_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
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
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [frame.memory];exact jneData i byte member
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs.trans jneQuiet.inputs,fresh,cursor,
      frame.owner.trans jneQuiet.owner,frame.running,(congrArg (fun x => x.reset) frame.inputs).trans jneReady.noReset,
      frame.reset.trans jneQuiet.previousReset,frame.phase.trans jneQuiet.boundary,frame.idle.trans jneQuiet.idle,
      frame.ack.trans jneQuiet.acknowledge,frame.unlocked,frame.nmi.trans jneQuiet.noNmi,
      (congrArg (fun x => x.intr) frame.inputs).trans jneReady.noIntr,
      (congrArg (fun f => f.trap) frame.flags).trans jneReady.noTrap,frame.grant,frame.decision⟩
  exact ⟨head,tail,reject,final,_,cell,rejectFound,RunControl.steps_trans jneRun run,cpu,cores,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,target,finalSI,finalSP,savedFinal,common,loaded,
    fun offset above bounded => (frame.stackWord offset).trans (jneWords offset above bounded),quiet⟩

/-- Current semantic CAR determines the same six-instruction run and both exits.
No equality to the original source head or successful comparison is assumed. -/
theorem fullCompile_native_source_current_guard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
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
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,arch,ip,si,sp,saved,common,loaded,words,quiet⟩ :=
    fullCompile_native_source_guard_bios_events world profiles haltProfile waitProfile compiled nodeBound pre data floor covered found entry queue next platform ready
  have guard := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  have target : final.bus.machine.arch.ip=BitVec.ofNat 16 (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then site+18 else reject) := by rw [ip,guard.2]
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr currentHead := by
    rw [arch]
    change (nativeSourceHeader5 head before.bus.machine.arch).regs .ax=_
    have same : nativeSourceHeader5 head before.bus.machine.arch=fullImageNativeJneArch (nativeSourceHeader4 head before.bus.machine.arch) :=
      (fullImage_native_jne_arch _).symm
    rw [same]
    exact guard.1
  exact ⟨head,tail,reject,final,events,original,rejectFound,run,cpu,core,bios,target,ax,si,sp,saved,common,loaded,words,quiet⟩

end SlispCompiler.Correctness
