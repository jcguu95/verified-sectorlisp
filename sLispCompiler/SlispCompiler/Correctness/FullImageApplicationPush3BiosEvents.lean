import SlispCompiler.Correctness.FullImageFreshPushDxEvents
import SlispCompiler.Correctness.FullImageFreshPushCxEvents
import SlispCompiler.Correctness.FullImageQueuedPushAxEvents
import SlispCompiler.Correctness.FullImageRegisterPushResources
import SlispCompiler.Correctness.FullImageApplicationEvlisCallBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual register PUSH retains compiler data under its real two-byte charge. -/
theorem fullImage_application_push_data {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : SectorLisp.X86.State} {limit reserve : Nat} {localEnvironment : Ptr}
    (register : SectorLisp.X86.Reg) (different : register ≠ .sp)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (data : DataBytesLoaded image st) (floor : 4098≤(st.regs .sp).toNat) :
    DataBytesLoaded image (SectorLisp.X86.execute (.push (.reg register)) 1 st) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := by
    simpa using SectorLisp.X86.word_decrement_toNat (st.regs .sp) 2 (by omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];omega,by rw [offset];have := pre.room.upper;omega⟩
  have memory := (fullImage_register_push_resources_frame register different st).2.2.2.2.2.2.2.2
  intro i byte member
  rw [memory]
  exact (data.fullImage_stack_store compiled layout (by rw [offset];omega) (value := st.regs register)) i byte member

theorem fullImage_application_push_dx_cpu {st : SectorLisp.X86.State}
    (byte : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0x52) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.execute (.push (.reg .dx)) 1 st) := by
  have fetched : SectorLisp.X86.fetch st=82::(SectorLisp.X86.fetch st).drop 1 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_=_
    have zero : st.ip+0=st.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch st)=some (.base (.base (.core (.push (.reg .dx)))),1) := by rw [fetched];rfl
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩

theorem fullImage_application_push_cx_cpu {st : SectorLisp.X86.State}
    (byte : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0x51) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.execute (.push (.reg .cx)) 1 st) := by
  have fetched : SectorLisp.X86.fetch st=81::(SectorLisp.X86.fetch st).drop 1 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_=_
    have zero : st.ip+0=st.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch st)=some (.base (.base (.core (.push (.reg .cx)))),1) := by rw [fetched];rfl
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩

theorem fullImage_application_push_ax_cpu {st : SectorLisp.X86.State}
    (byte : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0x50) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.execute (.push (.reg .ax)) 1 st) := by
  have fetched : SectorLisp.X86.fetch st=80::(SectorLisp.X86.fetch st).drop 1 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_=_
    have zero : st.ip+0=st.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch st)=some (.base (.base (.core (.push (.reg .ax)))),1) := by rw [fetched];rfl
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩

def fullImageApplicationPush3Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageQueuedPushAxReturned profiles (fullImageFreshPushCxReturned profiles (fullImageFreshPushDxReturned profiles before))

/-- Actual429/430 fetches derive queued50 at431; consuming it reaches fresh432.
Each stack write and both CPU/BIOS projections share the same endpoint. -/
theorem fullCompile_application_push3_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=429)
    (nativeReserve : 15912≤reserve) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageApplicationPush3Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch (fullImageApplicationPush3Returned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch (fullImageApplicationPush3Returned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      (fullImageApplicationPush3Returned profiles before).bus.machine.arch=SectorLisp.X86.evalApplicationPrep3 before.bus.machine.arch ∧
      (fullImageApplicationPush3Returned profiles before).bus.machine.arch.ip=432 ∧
      FullImageCallPre image semantic (fullImageApplicationPush3Returned profiles before).bus.machine.arch limit (reserve-6) localEnvironment ∧
      DataBytesLoaded image (fullImageApplicationPush3Returned profiles before).bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord (fullImageApplicationPush3Returned profiles before).bus.machine.arch .ss offset=
          SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageApplicationPush3Returned profiles before) := by
  let one := fullImageFreshPushDxReturned profiles before
  let two := fullImageFreshPushCxReturned profiles one
  let final := fullImageApplicationPush3Returned profiles before
  have window := fullCompile_evalApplicationPrelude_originalWindow compiled pre.runtimeWrites
  have opcode1 : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x52 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment];exact window 0 (by decide)
  have step1 := fullImage_fresh_push_dx_event_step profiles haltProfile waitProfile quiet.queue opcode1 quiet.owner platform
    quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have common1 : FullImageCallPre image semantic one.bus.machine.arch limit (reserve-2) localEnvironment :=
    fullImage_register_push_resources .dx (by decide) compiled pre (by omega)
  have data1 : DataBytesLoaded image one.bus.machine.arch :=
    fullImage_application_push_data .dx (by decide) compiled pre data (by have := pre.room.lower;omega)
  have ip1 : one.bus.machine.arch.ip=430 := by change before.bus.machine.arch.ip+1=430;rw [entry];rfl
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queue1 : one.bus.machine.prefetch.bytes=[] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have cursor1 : one.bus.machine.prefetch.nextOffset=430 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=430
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have grant1 := fullImage_fresh_push_dx_returned_noGrant profiles before quiet.unlocked quiet.noGrant
  have decision1 := fullImage_fresh_push_dx_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have quiet1 : FullImageGcRecursiveEventQuiet before one := {
    world:=rfl,inputs:=rfl,queue:=queue1,cursor:=cursor1.trans ip1.symm,owner:=quiet.owner,running:=rfl,
    noReset:=quiet.noReset,previousReset:=quiet.previousReset,boundary:=quiet.boundary,idle:=quiet.idle,
    acknowledge:=quiet.acknowledge,unlocked:=rfl,noNmi:=quiet.noNmi,noIntr:=quiet.noIntr,noTrap:=quiet.noTrap,noGrant:=grant1,decision:=decision1 }
  have window1 := fullCompile_evalApplicationPrelude_originalWindow compiled common1.runtimeWrites
  have opcode2 : one.bus.machine.arch.memory (fullImageRetCodeAddress one.bus.machine)=0x51 := by
    rw [fullImageRetCodeAddress,cursor1,common1.codeSegment];exact window1 1 (by decide)
  have step2 := fullImage_fresh_push_cx_event_step profiles haltProfile waitProfile queue1 opcode2 quiet1.owner platform
    quiet1.world quiet1.running quiet1.noReset quiet1.previousReset quiet1.boundary quiet1.idle quiet1.acknowledge decision1 grant1
  have common2 : FullImageCallPre image semantic two.bus.machine.arch limit (reserve-4) localEnvironment :=
    fullImage_register_push_resources .cx (by decide) compiled common1 (by omega)
  have data2 : DataBytesLoaded image two.bus.machine.arch :=
    fullImage_application_push_data .cx (by decide) compiled common1 data1 (by have := common1.room.lower;omega)
  have word2 : fullImageRetCodeWord one.bus.machine=0x5051 := by
    change SectorLisp.X86.read16 one.bus.machine.arch.memory (SectorLisp.X86.physical (one.bus.machine.arch.segments .cs) one.bus.machine.prefetch.nextOffset)=_
    rw [cursor1,common1.codeSegment]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 430+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 431 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window1 1 (by decide)
    have high := window1 2 (by decide)
    change one.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 430)=0x51 at low
    change one.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 431)=0x50 at high
    rw [low,high];rfl
  have fixed1 : one.bus.machine.arch.segments .cs=0x2000 := fixed
  have queue2 : two.bus.machine.prefetch.bytes=[0x50] := by
    change (fullImageRetFreshConsumed one.bus.machine).prefetch.bytes=[0x50]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed1,cursor1,word2];rfl
  have cursor2 : two.bus.machine.prefetch.nextOffset=432 := by
    change (fullImageRetFreshConsumed one.bus.machine).prefetch.nextOffset=432
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed1,cursor1]
  have ip2 : two.bus.machine.arch.ip=431 := by change one.bus.machine.arch.ip+1=431;rw [ip1];rfl
  have grant2 := fullImage_fresh_push_cx_returned_noGrant profiles one quiet1.unlocked grant1
  have decision2 := fullImage_fresh_push_cx_returned_decision profiles one quiet1.noNmi quiet1.noIntr quiet1.noTrap
  have step3 := fullImage_queued_push_ax_event_step profiles haltProfile waitProfile queue2 quiet.owner platform rfl rfl
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision2 grant2
  have common3 : FullImageCallPre image semantic final.bus.machine.arch limit (reserve-6) localEnvironment :=
    fullImage_register_push_resources .ax (by decide) compiled common2 (by omega)
  have data3 : DataBytesLoaded image final.bus.machine.arch :=
    fullImage_application_push_data (st := two.bus.machine.arch) .ax (by decide) compiled common2 data2 (by have := common2.room.lower;omega)
  have finalIP : final.bus.machine.arch.ip=432 := by change two.bus.machine.arch.ip+1=432;rw [ip2];rfl
  have queue3 : final.bus.machine.prefetch.bytes=[] := by
    change (Prefetch.consume two.bus.machine [] .firstByte).prefetch.bytes=[];simp [Prefetch.consume,queue2]
  have cursor3 : final.bus.machine.prefetch.nextOffset=432 := cursor2
  have grant3 := fullImage_queued_push_ax_returned_noGrant profiles two rfl grant2
  have decision3 := fullImage_queued_push_ax_returned_decision profiles two quiet.noNmi quiet.noIntr quiet.noTrap
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world:=rfl,inputs:=rfl,queue:=queue3,cursor:=cursor3.trans finalIP.symm,owner:=quiet.owner,running:=rfl,
    noReset:=quiet.noReset,previousReset:=quiet.previousReset,boundary:=quiet.boundary,idle:=quiet.idle,
    acknowledge:=quiet.acknowledge,unlocked:=rfl,noNmi:=quiet.noNmi,noIntr:=quiet.noIntr,noTrap:=quiet.noTrap,noGrant:=grant3,decision:=decision3 }
  have cpu1 := fullImage_application_push_dx_cpu (by simpa only [fullImageRetCodeAddress,quiet.cursor] using opcode1)
  have cpu2 := fullImage_application_push_cx_cpu (by simpa only [fullImageRetCodeAddress,cursor1,←ip1] using opcode2)
  have window2 := fullCompile_evalApplicationPrelude_originalWindow compiled common2.runtimeWrites
  have byte3 : two.bus.machine.arch.memory (SectorLisp.X86.physical (two.bus.machine.arch.segments .cs) two.bus.machine.arch.ip)=0x50 := by
    rw [ip2,common2.codeSegment];exact window2 2 (by decide)
  have cpu3 := fullImage_application_push_ax_cpu byte3
  have runtime : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ cpu1 (.succ cpu2 (.succ cpu3 (.zero _)))
  have core := SectorLisp.X86.ArchitectureCore.base_steps_lift runtime
  have bios := SectorLisp.X86.bios_execution_base_steps runtime biosWorld
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have oneSP : (one.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have twoSP : (two.bus.machine.arch.regs .sp).toNat=(one.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by have := common1.room.lower;omega)
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have first := fullImage_register_push_caller_word .dx (by decide) ss (by have := pre.room.lower;omega) pre.room.upper above bounded
    have second := fullImage_register_push_caller_word .cx (by decide) (st := one.bus.machine.arch) ss
      (by have := common1.room.lower;omega) common1.room.upper (by rw [oneSP];omega) bounded
    have third := fullImage_register_push_caller_word .ax (by decide) (st := two.bus.machine.arch) ss
      (by have := common2.room.lower;omega) common2.room.upper (by rw [twoSP,oneSP];omega) bounded
    exact third.trans (second.trans first)
  exact ⟨_,.next step1 (.next step2 (.next step3 (.refl _))),core,bios,rfl,finalIP,common3,data3,words,resumed⟩

end SlispCompiler.Correctness
