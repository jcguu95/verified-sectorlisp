import SlispCompiler.Correctness.FullImageInternSearchReloadSourceEvents
import SlispCompiler.Correctness.FullImageInternSearchRepresentation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Search reload is valid with the actual byte counter in CX and the heap
   frontier saved on stack. No successful execution premise or shadow-machine
   trace is used. Aided by Muse Spark and Codex. -/
private theorem fullImage_saved_reload_pop_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x5e] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageNativePopSiReturned queued profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch world world [] ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch ∧
      FullImageNativeEventReady before (fullImageNativePopSiReturned queued profiles before) ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.prefetch.bytes=
        (if queued then [] else (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes) ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.prefetch.nextOffset=
        (if queued then before.bus.machine.prefetch.nextOffset else (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset) := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x5e] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+(0#16)))).toNat]=[94]
    rw [BitVec.add_zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x5e]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.base (.core (.pop .si)))),1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have arch : (fullImageNativePopSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch := by cases queued <;> rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact ⟨_,1,decoded,.base false _ _ _⟩
  cases queued
  · simp only [Bool.false_eq_true,↓reduceIte] at queue next
    have nextIP : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := next.trans (BitVec.add_zero _)
    have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5e := by rw [fullImageRetCodeAddress,nextIP];exact opcode
    have run := fullImage_fresh_pop_si_event_step profiles haltProfile waitProfile queue actual ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_fresh_pop_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_pop_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePopSiReturned false profiles before) :=
      ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_fresh_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_fresh_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,quiet,bytes,cursor⟩
  · simp only [↓reduceIte] at queue next
    have run := fullImage_queued_pop_si_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_queued_pop_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_queued_pop_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePopSiReturned true profiles before) :=
      ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_queued_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_queued_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,quiet,bytes,cursor⟩


private theorem fullImage_saved_reload_push_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x56)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x56] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event
        (.ordinary (fullImageNativePushSiReturned queued profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePushSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePushSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageNativePushSiReturned queued profiles before).bus.machine.arch world world [] ∧
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.push (.reg .si)) 1 before.bus.machine.arch ∧
      FullImageNativeEventReady before (fullImageNativePushSiReturned queued profiles before) := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x56] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (before.bus.machine.arch.ip+(0#16)))).toNat]=[86]
    rw [BitVec.add_zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x56]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.base (.core (.push (.reg .si))))),1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have arch : (fullImageNativePushSiReturned queued profiles before).bus.machine.arch=
      SectorLisp.X86.execute (.push (.reg .si)) 1 before.bus.machine.arch := by cases queued <;> rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch := by
    rw [arch];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch := by
    rw [arch];exact ⟨_,1,decoded,.base false _ _ _⟩
  cases queued
  · simp only [Bool.false_eq_true,↓reduceIte] at queue next
    have nextIP : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := next.trans (BitVec.add_zero _)
    have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x56 := by
      rw [fullImageRetCodeAddress,nextIP];exact opcode
    have run := fullImage_fresh_push_si_event_step profiles haltProfile waitProfile queue actual ready.owner platform
      ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_fresh_push_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_push_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePushSiReturned false profiles before) :=
      ⟨rfl,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,
        phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,
        nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_fresh_push_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_fresh_push_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,quiet⟩
  · simp only [↓reduceIte] at queue next
    have run := fullImage_queued_push_si_event_step profiles haltProfile waitProfile queue ready.owner platform
      ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_queued_push_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_queued_push_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePushSiReturned true profiles before) :=
      ⟨rfl,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,
        phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,
        nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_queued_push_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_queued_push_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,quiet⟩

theorem fullCompile_intern_search_reload_saved_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat}
    {frontier : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x5e]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ middle final first second,
      middle=fullImageNativePopSiReturned (decide (target%2≠0)) profiles before ∧
      final=fullImageNativePushSiReturned (decide (target%2=0)) profiles middle ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) [first,second] (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.internCandidateReload2 before.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) := by
  obtain ⟨actual,next,actualFound,_,base,popWindow,_,_,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
  have same : actual=target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target [0x5e] :=
    NativeSourceLiteralLoaded.of_code base popWindow pre.projection.nativeCode
  have byte := literal 0 0x5e (by decide)
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  rw [←cs] at byte
  have opcode : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e := by
    simpa only [Nat.add_zero,entry] using byte
  let popQueued : Bool := decide (target%2≠0)
  have popQueue : before.bus.machine.prefetch.bytes=if popQueued then [0x5e] else [] := by
    by_cases even : target%2=0 <;> simpa [popQueued,even] using queue
  have popCursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if popQueued then 1 else 0) := by
    by_cases even : target%2=0 <;> simpa [popQueued,even,entry,BitVec.ofNat_add] using cursor
  obtain ⟨first,popRun,popCpu,popCore,_,popArch,popReady,_,_⟩ :=
    fullImage_saved_reload_pop_events popQueued world profiles haltProfile waitProfile
      opcode popQueue popCursor platform ready
  let middle := fullImageNativePopSiReturned popQueued profiles before
  obtain ⟨pushQueue,pushCursor,pushOpcode⟩ := fullCompile_intern_search_pop_prefetch profiles compiled
    pre.projection.nativeCode pre.projection.codeSegment found entry cursor
  let pushQueued : Bool := decide (target%2=0)
  have pushQueueInput : middle.bus.machine.prefetch.bytes=if pushQueued then [0x56] else [] := by
    by_cases even : target%2=0 <;> simpa [middle,popQueued,pushQueued,even] using pushQueue
  have pushCursorInput : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+(if pushQueued then 1 else 0) := by
    by_cases even : target%2=0 <;> simpa [middle,popQueued,pushQueued,even] using pushCursor
  obtain ⟨second,pushRun,pushCpu,pushCore,_,pushArch,pushReady⟩ :=
    fullImage_saved_reload_push_events pushQueued world profiles haltProfile waitProfile
      pushOpcode pushQueueInput pushCursorInput platform popReady.at_final
  let final := fullImageNativePushSiReturned pushQueued profiles middle
  have arch : final.bus.machine.arch=SectorLisp.X86.internCandidateReload2 before.bus.machine.arch := by
    rw [pushArch,popArch];rfl
  have cancel (word : Word) : word+2-2=word := by
    apply BitVec.eq_of_toNat_eq
    have bound := word.isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub];omega
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [arch]
    change SectorLisp.X86.write16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp+2-2))
      (SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp))=before.bus.machine.arch.memory
    rw [cancel];exact SectorLisp.X86.write16_read_back _ _
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch];exact cancel _
  have si : final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [arch];rfl
  have ip : final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 := by
    rw [arch];change before.bus.machine.arch.ip+1+1=before.bus.machine.arch.ip+2
    simp [BitVec.add_assoc]
  have reloadRegs := (fullImage_intern_reload_frame before.bus.machine.arch).2.2.2.2.2
  have resources : FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve := by
    apply pre.readonly_frame compiled memory segments
    · rw [arch];exact reloadRegs .bp (by decide)
    · exact sp
    · rw [arch];exact reloadRegs .bx (by decide)
    · exact congrArg (fun f => f.direction) flags
  have finalReady : FullImageNativeEventReady before final := popReady.trans pushReady
  obtain ⟨finalQueue,finalCursor⟩ := fullCompile_intern_search_reload_prefetch profiles compiled pre.projection.nativeCode pre.projection.codeSegment found entry cursor
  exact ⟨middle,final,first,second,rfl,rfl,
    .next popRun (.next pushRun (.refl _)),
    .succ popCpu (.succ pushCpu (.zero _)),
    .succ popCore (.succ pushCore (.zero _)),
    .cpu popCpu (.cpu pushCpu (.zero _ world)),arch,memory,segments,flags,sp,si,ip,resources,finalReady,finalQueue,finalCursor⟩
theorem fullCompile_intern_search_fresh_pop_prefetch
    (profiles : ExecutionData.Profiles) {text : String} {image : Image}
    {before : InputControl.State Memory} {target : Nat}
    (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target) :
    let middle := fullImageNativePopSiReturned false profiles before
    middle.bus.machine.prefetch.bytes=(if target%2=0 then [0x56] else []) ∧
    middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+(if target%2=0 then 1 else 0) ∧
    middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0x56 := by
  obtain ⟨actual,next,actualFound,_,base,popWindow,pushWindow,_,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
  have same : actual=target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  have pushRelative : target-image.layout.codeStart+1=(target+1)-image.layout.codeStart := by omega
  rw [pushRelative] at pushWindow
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+1) [0x56] :=
    NativeSourceLiteralLoaded.of_code (by omega) pushWindow code
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+1)))=0x56 := by
    simpa only [Nat.add_zero,cs] using literal 0 0x56 (by decide)
  have size := congrArg List.length pushWindow
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+1<65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 target))=0x56 :=
    (fullImageCode_word_bytes before.bus.machine target fixed bound).2.trans byte
  by_cases even : target%2=0
  · have selected : decide (target%2≠0)=false := by simp [even]
    have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target := by simpa [even] using cursor
    have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
      change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=true
      rw [next,fullImageCode_alignment before.bus.machine target fixed (by omega)]
      simp [even]
    have highRet : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x56 := by
      simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,next,fullImageFreshTripleWord] using high
    obtain ⟨bytes,offset,_,_,segments,memory,_,ip⟩ := fullImage_fresh_pop_si_returned_frame profiles before
    dsimp only [fullImageNativePopSiReturned]
    simp only [Bool.false_eq_true,ite_false,even,ite_true]
    refine ⟨?_,?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned,highRet]
    · rw [offset,ip];simp only [fullImageRetFreshConsumed,aligned,ite_true]
      rw [next,entry];simp [BitVec.add_assoc]
    · rw [memory,segments,ip,entry]
      simpa [BitVec.ofNat_add] using byte
  · have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target := cursor
    have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
      change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=false
      rw [next,fullImageCode_alignment before.bus.machine target fixed (by omega)]
      simp [even]
    obtain ⟨bytes,offset,_,_,segments,memory,_,ip⟩ := fullImage_fresh_pop_si_returned_frame profiles before
    dsimp only [fullImageNativePopSiReturned]
    simp only [Bool.false_eq_true,ite_false,even]
    refine ⟨?_,?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned]
    · rw [offset,ip];simp only [fullImageRetFreshConsumed,aligned]
      rw [next,entry];simp
    · rw [memory,segments,ip,entry]
      simpa [BitVec.ofNat_add] using byte

theorem fullCompile_intern_search_fresh_reload_prefetch
    (profiles : ExecutionData.Profiles) {text : String} {image : Image}
    {before : InputControl.State Memory} {target : Nat}
    (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target) :
    let middle := fullImageNativePopSiReturned false profiles before
    let final := fullImageNativePushSiReturned (decide (target%2=0)) profiles middle
    final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
    final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) := by
  let middle := fullImageNativePopSiReturned false profiles before
  obtain ⟨_,offset,_⟩ := fullCompile_intern_search_fresh_pop_prefetch profiles compiled code cs found entry cursor
  have ip : middle.bus.machine.arch.ip=before.bus.machine.arch.ip+1 := by
    rfl
  have memory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rfl
  have segments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by
    rfl
  by_cases even : target%2=0
  · have selected : decide (target%2=0)=true := by simp [even]
    dsimp only [fullImageNativePushSiReturned]
    rw [selected]
    simp only [ite_true]
    obtain ⟨bytes,next,_,_,_,_,_,_⟩ := fullImage_queued_push_si_returned_frame profiles middle
    refine ⟨?_,?_⟩
    · simpa [middle,even,fullImageQueuedPushSiConsumed,Prefetch.consume] using bytes
    · rw [next]
      change middle.bus.machine.prefetch.nextOffset=_
      rw [offset,ip,entry];simp [even,BitVec.ofNat_add,BitVec.add_assoc]
  · have selected : decide (target%2=0)=false := by simp [even]
    have nextOffset : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1) := by
      rw [offset,ip,entry];simp [even,BitVec.ofNat_add]
    obtain ⟨actual,next,actualFound,_,base,_,_,movWindow,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
    have same : actual=target := by
      rw [found] at actualFound
      exact (Except.ok.inj actualFound).symm
    subst actual
    have relative : target-image.layout.codeStart+2=(target+2)-image.layout.codeStart := by omega
    rw [relative] at movWindow
    have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+2) [0x89,0xe9] :=
      NativeSourceLiteralLoaded.of_code (by omega) movWindow code
    have byte : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+2)))=0x89 := by
      rw [memory,segments,cs]
      simpa only [Nat.add_zero] using literal 0 0x89 (by decide)
    have size := congrArg List.length movWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    have bound : target+2<65536 := by omega
    have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
      rw [segments,cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
    have high : BusAccess.highByte (fullImageFreshTripleWord middle.bus.machine (BitVec.ofNat 16 (target+1)))=0x89 :=
      (fullImageCode_word_bytes middle.bus.machine (target+1) fixed (by omega)).2.trans
        (by simpa only [show target+1+1=target+2 by omega] using byte)
    have aligned : (PrefetchBus.target middle.bus.machine).aligned=true := by
      change fullImageGcGuardCodeAligned middle.bus.machine middle.bus.machine.prefetch.nextOffset=true
      rw [nextOffset,fullImageCode_alignment middle.bus.machine (target+1) fixed (by omega)]
      have e : (target+1)%2=0 := by omega
      simp [e]
    have highRet : BusAccess.highByte (fullImageRetCodeWord middle.bus.machine)=0x89 := by
      simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,nextOffset,fullImageFreshTripleWord] using high
    dsimp only [fullImageNativePushSiReturned]
    rw [selected]
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨bytes,next,_,_,_,_,_,_⟩ := fullImage_fresh_push_si_returned_frame profiles middle
    refine ⟨?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned,highRet,even]
    · rw [next];simp only [fullImageRetFreshConsumed,aligned,ite_true]
      rw [nextOffset];simp [even,BitVec.ofNat_add,BitVec.add_assoc]

theorem fullCompile_intern_search_fresh_reload_saved_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat}
    {frontier : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ middle final first second,
      middle=fullImageNativePopSiReturned false profiles before ∧
      final=fullImageNativePushSiReturned (decide (target%2=0)) profiles middle ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) [first,second] (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.internCandidateReload2 before.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) := by
  obtain ⟨actual,next,actualFound,_,base,popWindow,_,_,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
  have same : actual=target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target [0x5e] :=
    NativeSourceLiteralLoaded.of_code base popWindow pre.projection.nativeCode
  have byte := literal 0 0x5e (by decide)
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  rw [←cs] at byte
  have opcode : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e := by
    simpa only [Nat.add_zero,entry] using byte
  let popQueued : Bool := false
  have popQueue : before.bus.machine.prefetch.bytes=if popQueued then [0x5e] else [] := by
    simpa [popQueued] using queue
  have popCursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if popQueued then 1 else 0) := by
    simpa [popQueued,entry] using cursor
  obtain ⟨first,popRun,popCpu,popCore,_,popArch,popReady,_,_⟩ :=
    fullImage_saved_reload_pop_events popQueued world profiles haltProfile waitProfile
      opcode popQueue popCursor platform ready
  let middle := fullImageNativePopSiReturned popQueued profiles before
  obtain ⟨pushQueue,pushCursor,pushOpcode⟩ := fullCompile_intern_search_fresh_pop_prefetch profiles compiled
    pre.projection.nativeCode pre.projection.codeSegment found entry cursor
  let pushQueued : Bool := decide (target%2=0)
  have pushQueueInput : middle.bus.machine.prefetch.bytes=if pushQueued then [0x56] else [] := by
    by_cases even : target%2=0 <;> simpa [middle,popQueued,pushQueued,even] using pushQueue
  have pushCursorInput : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+(if pushQueued then 1 else 0) := by
    by_cases even : target%2=0 <;> simpa [middle,popQueued,pushQueued,even] using pushCursor
  obtain ⟨second,pushRun,pushCpu,pushCore,_,pushArch,pushReady⟩ :=
    fullImage_saved_reload_push_events pushQueued world profiles haltProfile waitProfile
      pushOpcode pushQueueInput pushCursorInput platform popReady.at_final
  let final := fullImageNativePushSiReturned pushQueued profiles middle
  have arch : final.bus.machine.arch=SectorLisp.X86.internCandidateReload2 before.bus.machine.arch := by
    rw [pushArch,popArch];rfl
  have cancel (word : Word) : word+2-2=word := by
    apply BitVec.eq_of_toNat_eq
    have bound := word.isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub];omega
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [arch]
    change SectorLisp.X86.write16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp+2-2))
      (SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp))=before.bus.machine.arch.memory
    rw [cancel];exact SectorLisp.X86.write16_read_back _ _
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch];exact cancel _
  have si : final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [arch];rfl
  have ip : final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 := by
    rw [arch];change before.bus.machine.arch.ip+1+1=before.bus.machine.arch.ip+2
    simp [BitVec.add_assoc]
  have reloadRegs := (fullImage_intern_reload_frame before.bus.machine.arch).2.2.2.2.2
  have resources : FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve := by
    apply pre.readonly_frame compiled memory segments
    · rw [arch];exact reloadRegs .bp (by decide)
    · exact sp
    · rw [arch];exact reloadRegs .bx (by decide)
    · exact congrArg (fun f => f.direction) flags
  have finalReady : FullImageNativeEventReady before final := popReady.trans pushReady
  obtain ⟨finalQueue,finalCursor⟩ := fullCompile_intern_search_fresh_reload_prefetch profiles compiled pre.projection.nativeCode pre.projection.codeSegment found entry cursor
  exact ⟨middle,final,first,second,rfl,rfl,
    .next popRun (.next pushRun (.refl _)),
    .succ popCpu (.succ pushCpu (.zero _)),
    .succ popCore (.succ pushCore (.zero _)),
    .cpu popCpu (.cpu pushCpu (.zero _ world)),arch,memory,segments,flags,sp,si,ip,resources,finalReady,finalQueue,finalCursor⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_reload_saved_source_events
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_fresh_pop_prefetch
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_fresh_reload_prefetch
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_fresh_reload_saved_source_events
