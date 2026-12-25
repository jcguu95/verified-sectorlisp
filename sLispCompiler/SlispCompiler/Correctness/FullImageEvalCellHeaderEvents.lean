import SlispCompiler.Correctness.FullImageEvalCellLodsEvents
import SlispCompiler.Correctness.FullImageEvalCellMovEvents
import SlispCompiler.Correctness.FullImageXchgSiFreshEvents
import SlispCompiler.Correctness.FullImageNativeCmpAxQueue

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The real header changes AX/SI/DI while retaining full source/spare/code,
stack-room and environment resources. -/
theorem fullImage_eval_cell_header_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : ArchitecturalState} {limit reserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) :
    FullImageCallPre image semantic (SectorLisp.X86.evalCell4 st) limit reserve localEnvironment := by
  have evaluation := SectorLisp.X86.eval_cell_header_eval_memory pre.representation.runtime.evaluation
  have representation := SectorLisp.X86.runtime_spare_readonly_rep pre.representation evaluation rfl rfl
  have sp : (SectorLisp.X86.evalCell4 st).regs .sp=st.regs .sp := rfl
  have room : SectorLisp.X86.RuntimeStackRoom semantic (SectorLisp.X86.evalCell4 st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  exact fullImageCallPre_control_frame pre representation room pre.nativeCode pre.runtimeWrites pre.patchedRuntime rfl rfl rfl rfl

/-- Actual XCHG415/LODSW416/queuedCMP417/MOV420 run on one event/Core/CPU/Bios
endpoint. The natural AD/3D refill supplies the queued CMP, with real DS reads
and full source operator/argument identities. -/
theorem fullCompile_eval_cell_header_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve address : Nat} {localEnvironment function arguments : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=415)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (function,arguments))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      final.bus.machine.arch=SectorLisp.X86.evalCell4 before.bus.machine.arch ∧
      FullImageEvalCellHeaderPost image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let one := fullImageXchgSiFreshReturned profiles before
  let two := fullImagePairlisLodsReturned profiles one
  let three := fullImageNativeCmpAxReturned true profiles 417 12 two
  let final := fullImageEvalCellMovReturned profiles three
  have window := fullCompile_evalCellHeader_originalWindow compiled pre.runtimeWrites
  have code415 : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 415)=0x96 := window 0 (by decide)
  have code416 : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 416)=0xad := window 1 (by decide)
  have code417 : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 417)=0x3d := window 2 (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x96 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment];exact code415
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have run1 := fullImage_xchg_si_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform
    quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have ip1 : one.bus.machine.arch.ip=416 := by change before.bus.machine.arch.ip+1=416;rw [entry];rfl
  have queue1 : one.bus.machine.prefetch.bytes=[] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have cursor1 : one.bus.machine.prefetch.nextOffset=416 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=416
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have quiet1 : FullImageGcRecursiveEventQuiet before one :=
    ⟨rfl,rfl,queue1,cursor1.trans ip1.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,
      rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_xchg_si_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_xchg_si_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have fresh1 : FullImageGcRecursiveEventQuiet one one := {quiet1 with inputs:=rfl}
  obtain ⟨run2,core2,arch2⟩ := fullCompile_eval_cell_lods_events (before:=one) profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment ip1 platform fresh1
  have same2 : two.bus.machine.arch=SectorLisp.X86.evalCell2 before.bus.machine.arch := by rw [arch2];rfl
  have ip2 : two.bus.machine.arch.ip=417 := by rw [arch2];change one.bus.machine.arch.ip+1=417;rw [ip1];rfl
  have word : fullImageRetCodeWord one.bus.machine=0x3dad := by
    change SectorLisp.X86.read16 before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) one.bus.machine.prefetch.nextOffset)=0x3dad
    rw [cursor1,pre.codeSegment]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 416+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 417 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,code416,code417]
    rfl
  have fixed1 : one.bus.machine.arch.segments .cs=0x2000 := fixed
  have queue2 : two.bus.machine.prefetch.bytes=[0x3d] := by
    change (fullImageRetFreshConsumed one.bus.machine).prefetch.bytes=[0x3d]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed1,cursor1,word];rfl
  have cursor2 : two.bus.machine.prefetch.nextOffset=418 := by
    change (fullImageRetFreshConsumed one.bus.machine).prefetch.nextOffset=418
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed1,cursor1]
  have ready2 : FullImageNativeEventReady one two :=
    ⟨rfl,rfl,fresh1.owner,rfl,fresh1.noReset,fresh1.previousReset,fresh1.boundary,fresh1.idle,fresh1.acknowledge,rfl,
      fresh1.noNmi,fresh1.noIntr,fresh1.noTrap,fullImage_pairlis_lods_noGrant profiles one fresh1.unlocked fresh1.noGrant,
      fullImage_pairlis_lods_decision profiles one fresh1.noNmi fresh1.noIntr fresh1.noTrap⟩
  have bytes : FullImageNativeCmpAxBytes two.bus.machine 417 12 := by
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 417)=0x3d ∧
      before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 418)=BusAccess.lowByte 12 ∧
      before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 419)=BusAccess.highByte 12
    rw [pre.codeSegment]
    exact ⟨code417,window 3 (by decide),window 4 (by decide)⟩
  have run3 := fullImage_native_cmp_ax_event_step true profiles haltProfile waitProfile bytes fixed (by decide) queue2 cursor2 (by decide)
    ready2.owner platform ready2.world ready2.running ready2.noReset ready2.previousReset ready2.boundary ready2.idle ready2.acknowledge ready2.decision
  have arch3 : three.bus.machine.arch=SectorLisp.X86.evalCell3 before.bus.machine.arch := by
    rw [(fullImage_native_cmp_ax_returned_frame profiles true 417 12 two).1,fullImage_native_cmp_ax_arch,same2];rfl
  have ip3 : three.bus.machine.arch.ip=420 := by
    rw [(fullImage_native_cmp_ax_returned_frame profiles true 417 12 two).1,fullImage_native_cmp_ax_arch]
    change two.bus.machine.arch.ip+3=420;rw [ip2];rfl
  have queue3 : three.bus.machine.prefetch.bytes=[] := by
    rw [(fullImage_native_cmp_ax_returned_frame profiles true 417 12 two).2.1];rfl
  have cursor3 : three.bus.machine.prefetch.nextOffset=420 := by
    rw [(fullImage_native_cmp_ax_returned_frame profiles true 417 12 two).2.1];rfl
  have ready3 := fullImage_native_cmp_ax_returned_ready true profiles 417 12 two ({ready2 with inputs:=rfl} : FullImageNativeEventReady two two)
  have quiet3 : FullImageGcRecursiveEventQuiet three three := {(ready3.fresh queue3 (cursor3.trans ip3.symm)) with inputs:=rfl}
  have runtime3 : RuntimePatchesLoaded image three.bus.machine.arch := by rw [arch3];exact pre.runtimeWrites
  have cs3 : three.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by rw [arch3];exact pre.codeSegment
  obtain ⟨run4,core4,arch4⟩ := fullCompile_eval_cell_mov_events profiles haltProfile waitProfile compiled runtime3 cs3 platform ip3 quiet3
  have same4 : final.bus.machine.arch=SectorLisp.X86.evalCell4 before.bus.machine.arch := by rw [arch4,arch3];rfl
  have tailQuiet := fullImage_eval_cell_mov_quiet profiles three ip3 quiet3
  have ready := ((quiet1.toNativeReady.trans ready2).trans ready3).trans tailQuiet.toNativeReady
  have cpu := (fullCompile_evalCellHeader_cpu_steps compiled pre.runtimeWrites pre.codeSegment entry).1
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    rw [same4];exact SectorLisp.X86.bios_execution_base_steps cpu biosWorld
  have post := (fullCompile_evalCellHeader_execution compiled pre.runtimeWrites pre.codeSegment entry pre.representation.runtime.evaluation cell expressionWord pre.direction).2
  have common := fullImage_eval_cell_header_resources pre
  have frame := SectorLisp.X86.eval_cell_header_frame before.bus.machine.arch
  refine ⟨final,_,.next run1 (.next run2 (.next run3 (.next run4 (.refl _)))),?_,bios,SectorLisp.X86.bios_execution_observed bios,
    same4,?_,?_,?_,?_,?_,ready.fresh tailQuiet.queue tailQuiet.cursor⟩
  · rw [same4];exact SectorLisp.X86.ArchitectureCore.base_steps_lift cpu
  · rw [same4];exact post
  · rw [same4];exact common
  · intro i byte member;rw [same4,frame.memory];exact data i byte member
  · rw [same4];rfl
  · intro offset;rw [same4];unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments]

end SlispCompiler.Correctness
