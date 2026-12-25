import SlispCompiler.Correctness.FullImageEvalCellBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeCmpAxQueue

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_cmp_ax_returned_cpu (immediate : Word) (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageNativeCmpAxBytes before.bus.machine site immediate)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeCmpAxReturned queued profiles site immediate before).bus.machine.arch := by
  rw [(fullImage_native_cmp_ax_returned_frame profiles queued site immediate before).1,fullImage_native_cmp_ax_arch]
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0x3d,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    simp only [Nat.add_zero,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_cmp_ax_core_decode immediate ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

/-- The actual fresh CMP424 consumes3D/12/00 and retains real74 at427.
Its source comparison and SAME CPU/event/Bios successor are derived. -/
theorem fullCompile_eval_cond_compare_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=424)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=427 ∧
      final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x74 427 428 := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ := fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  let final := fullImageNativeCmpAxReturned false profiles 424 18 before
  have run := fullImage_native_cmp_ax_event_step false profiles haltProfile waitProfile cmpBytes fixed (by decide)
    quiet.queue (by rw [quiet.cursor,entry];rfl) (by simp) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_native_cmp_ax_returned_core false profiles 424 18 before cmpBytes entry
  have cpu := fullImage_native_cmp_ax_returned_cpu 18 false profiles 424 before cmpBytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_cmp_ax_returned_frame profiles false 424 18 before
  have finalIP : final.bus.machine.arch.ip=427 := by rw [ip,entry];rfl
  have zero : final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) := by
    rw [arch,fullImage_native_cmp_ax_arch];rfl
  have common := pre.readonly_control memory segments regs (by rw [arch,fullImage_native_cmp_ax_arch];rfl)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have queue := fullImage_native_cmp_ax_returned_fresh_queue profiles before 424 18 0x74 fixed (by decide) condBytes.1
  have ready := fullImage_native_cmp_ax_returned_ready false profiles 424 18 before quiet.toNativeReady
  exact ⟨final,_,run,core,bios,finalIP,zero,regs,segments,memory,common,loaded,words,
    ready.queued (by simpa using queue.1) (by simpa using queue.2) finalIP⟩

end SlispCompiler.Correctness
