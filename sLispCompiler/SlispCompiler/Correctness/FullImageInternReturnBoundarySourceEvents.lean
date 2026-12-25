import SlispCompiler.Correctness.FullImageInternSearchPopSourceBiosEvents
import SlispCompiler.Correctness.FullImageFreshPopCxEvents
import SlispCompiler.Correctness.FullImageNativeRetLiveExecution
import SlispCompiler.Correctness.FullImageInternPopFrontierResources
import SlispCompiler.Correctness.FullImageReturnedExecutionResources
import SlispCompiler.Correctness.FullImageInternReturnBytes
import SlispCompiler.Correctness.FullImageNativeSourceLiveMovePopBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
/- Actual saved-frontier POP CX and real caller RET. Aided by Muse Spark and Codex. -/
private theorem fullImage_intern_ret_event_execution (world : SectorLisp.X86.BiosWorld)
    (queued : Bool) {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0xc3)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xc3] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageAssocRetReturned profiles before
  have run : ∃ event,RunControl.Step environment profiles haltProfile waitProfile
      (.ordinary before) event (.ordinary final) := by
    cases queued
    · simp only [Bool.false_eq_true,ite_false] at queue next
      have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by
        have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
        exact next.trans zero
      have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xc3 := by
        simpa only [fullImageRetCodeAddress,cursor] using opcode
      have step := fullImage_ret_fresh_event_step profiles haltProfile waitProfile queue actual quiet.owner
        platform quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle
        quiet.acknowledge quiet.decision quiet.noGrant
      rw [fullImage_native_ret_returned_same] at step
      exact ⟨_,step⟩
    · simp only [ite_true] at queue
      exact ⟨_,fullImage_native_ret_queued_event_step profiles haltProfile waitProfile queue platform quiet⟩
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=
      195::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=195::_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core .ret))),1) := by rw [fetched];rfl
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨.base (.base (.base (.core .ret))),1,decoded,.base false (.base (.base (.core .ret))) 1 before.bus.machine.arch⟩
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    fullImageCons_base_cpu decoded
  have bios := SectorLisp.X86.bios_execution_base_steps (SectorLisp.X86.RuntimeCore.Steps.succ cpu (.zero _)) world
  have arch : final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch := rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageAssocRetReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageAssocRetReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  obtain ⟨event,step⟩ := run
  refine ⟨final,event,step,core,cpu,bios,arch,rfl,rfl,?_,(fun _ => rfl),finalQuiet⟩
  intro reg distinct
  rw [arch]
  simp only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,distinct,ite_false]

private theorem fullImage_intern_pop_cx_event_execution
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x59)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageFreshPopCxReturned profiles before)) ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageFreshPopCxReturned profiles before).bus.machine.arch world world [] ∧
      FullImageNativeEventReady before (fullImageFreshPopCxReturned profiles before) := by
  have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x59 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have run := fullImage_fresh_pop_cx_event_step profiles haltProfile waitProfile queue actual ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=89::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=89::_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.pop .cx)))),1) := by rw [fetched];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageFreshPopCxReturned profiles before).bus.machine.arch :=
    fullImageCons_base_cpu decoded
  obtain ⟨bytes,cursor,sp,cx,segments,memory,flags,ip⟩ := fullImage_fresh_pop_cx_returned_frame profiles before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_pop_cx_returned_control profiles before
  have quiet : FullImageNativeEventReady before (fullImageFreshPopCxReturned profiles before) :=
    ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,
      phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,
      ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
      fullImage_fresh_pop_cx_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_fresh_pop_cx_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨_,run,.cpu cpu (.zero _ world),quiet⟩

theorem fullCompile_intern_return_boundary_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {frontier : Word} {limit reserve target : Nat}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 33=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=[]) (cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+4) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .cx=frontier ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+4 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.cx → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,popWindow,retWindow⟩ := fullCompile_nativeInternReturnCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target-image.layout.codeStart+1=target+1-image.layout.codeStart := by omega
  have popLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch target [0x59] :=
    NativeSourceLiteralLoaded.of_code base popWindow pre.projection.nativeCode
  have retLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+1) [0xc3] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa only [relative,List.length_cons,List.length_nil,Nat.zero_add] using retWindow) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have popOpcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x59 := by
    rw [cs,entry];simpa only [Nat.add_zero] using popLiteral 0 0x59 (by decide)
  have retByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (target+1)))=0xc3 := by
    rw [cs];simpa only [Nat.add_zero] using retLiteral 0 0xc3 (by decide)
  have size := congrArg List.length retWindow
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+2≤65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨popEvent,popRun,popBios,popReady⟩ := fullImage_intern_pop_cx_event_execution world profiles haltProfile waitProfile queue cursor popOpcode platform ready
  let popped := fullImageFreshPopCxReturned profiles before
  obtain ⟨popBytes,popCursor,popSp,popCx,popSegments,popMemory,popFlags,popIp⟩ := fullImage_fresh_pop_cx_returned_frame profiles before
  have natural := fullImage_native_fresh_single_queue before.bus.machine target 0xc3 fixed bound (cursor.trans entry) retByte
  let queued : Bool := decide (target%2=0)
  have retQueue : popped.bus.machine.prefetch.bytes=if queued then [0xc3] else [] := by
    rw [popBytes,natural.1];simp [queued]
  have retCursor : popped.bus.machine.prefetch.nextOffset=popped.bus.machine.arch.ip+(if queued then 1 else 0) := by
    rw [popCursor,natural.2,popIp,entry];by_cases even : target%2=0 <;> simp [queued,even,BitVec.ofNat_add,BitVec.add_assoc]
  have retOpcode : popped.bus.machine.arch.memory (SectorLisp.X86.physical (popped.bus.machine.arch.segments .cs) popped.bus.machine.arch.ip)=0xc3 := by
    rw [popMemory,popSegments,popIp,entry];simpa [BitVec.ofNat_add] using retByte
  obtain ⟨final,retEvent,retRun,retCore,retCpu,retBios,retArch,retIp,retSp,retRegs,retWords,retQuiet⟩ :=
    fullImage_intern_ret_event_execution world queued profiles haltProfile waitProfile retOpcode retQueue retCursor platform popReady.at_final
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [retArch];exact popMemory
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [retArch];exact popSegments
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [retArch];exact popFlags
  have cx : final.bus.machine.arch.regs .cx=frontier :=
    (retRegs .cx (by decide)).trans (popCx.trans pre.saved)
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+4 := by rw [retSp,popSp,BitVec.add_assoc];rfl
  have popRegs (reg : SectorLisp.X86.Reg) (notCx : reg≠.cx) (notSp : reg≠.sp) : popped.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    change (SectorLisp.X86.execute (.pop .cx) 1 before.bus.machine.arch).regs reg=before.bus.machine.arch.regs reg
    simp only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,notCx,notSp,ite_false]
  have regs (reg : SectorLisp.X86.Reg) (notCx : reg≠.cx) (notSp : reg≠.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (retRegs reg notSp).trans (popRegs reg notCx notSp)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have returned : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [retIp,popSp];unfold SectorLisp.X86.loadWord;rw [popMemory,popSegments]
  have popResources := pre.pop_frontier_frame popMemory popSegments (popCx.trans pre.saved)
    (popRegs .bp (by decide) (by decide)) (popRegs .bx (by decide) (by decide)) popSp upper
    (congrArg (fun f => f.direction) popFlags)
  have retMemory : final.bus.machine.arch.memory=popped.bus.machine.arch.memory := by rw [retArch];rfl
  have retSegments : final.bus.machine.arch.segments=popped.bus.machine.arch.segments := by rw [retArch];rfl
  have retRegisters : final.bus.machine.arch.regs=(SectorLisp.X86.setReg popped.bus.machine.arch .sp (popped.bus.machine.arch.regs .sp+2)).regs := by
    rw [retArch];rfl
  have resources : FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+4) := by
    simpa only [Nat.add_assoc] using popResources.return_boundary_restore retMemory retSegments retRegisters
      (show final.bus.machine.arch.flags.direction=popped.bus.machine.arch.flags.direction by rw [retArch];rfl)
  have bios := SectorLisp.X86.bios_execution_append popBios retBios
  simp only [List.nil_append] at bios
  exact ⟨final,[popEvent,retEvent],.next popRun (.next retRun (.refl _)),SectorLisp.X86.bios_execution_steps bios,bios,resources,
    returned,cx,stack,memory,segments,flags,regs,words,(popReady.trans retQuiet.toNativeReady).fresh retQuiet.queue retQuiet.cursor,
    keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_return_boundary_source_events
