import SlispCompiler.Correctness.FullImageInternAppendPushPrefetch
import SlispCompiler.Correctness.FullImageInternAppendResources
import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual append32 PUSH AX preserves token, caller and source resources.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_push_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve childReserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (highScratch : 32768≤scratch) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels 32=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=[]) (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageFreshPushAxReturned profiles before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.push (.reg .ax)) 1 before.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier (before.bus.machine.arch.regs .ax) limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+1) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x89] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,pushWindow,_,_,_,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target [0x50] :=
    NativeSourceLiteralLoaded.of_code base pushWindow pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte := literal 0 0x50 (by decide)
  rw [←cs] at byte
  have opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x50 := by
    simpa only [Nat.add_zero,entry] using byte
  obtain ⟨event,run,cpu,core,bios,arch,postReady⟩ := fullImage_native_push_ax_event_ready world profiles haltProfile waitProfile opcode queue
    (cursor.trans entry.symm) platform ready
  let final := fullImageFreshPushAxReturned profiles before
  have resources : FullImageInternAppendResources image semantic final.bus.machine.arch frontier (before.bus.machine.arch.regs .ax) limit childReserve := by
    rw [arch];exact pre.append_push compiled covered
  have roomLower : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.projection.room.lower
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have upper : (before.bus.machine.arch.regs .sp).toNat+1<32768 := pre.projection.room.upper
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    change (SectorLisp.X86.setReg before.bus.machine.arch .cx frontier).segments .ss=0x7c0
    rw [pre.projection.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.projection.representation.runtime.evaluation.heap.ds
  have highFrame (offset : Nat) (lo : 32768≤offset) (hi : offset<65536) :
      final.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (BitVec.ofNat 16 offset))=
        before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (BitVec.ofNat 16 offset)) := by
    rw [arch]
    apply fullImage_register_push_byte_frame .ax (by decide) ss lower upper
    right
    rw [ds,SectorLisp.X86.physical_boot_toNat]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi];omega
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside
      rw [segments,highFrame (scratch+i) (by omega) (by have := tokenRep.bound;omega)]
      exact tokenRep.bytes i inside
    · rw [segments,highFrame (scratch+token.length) (by omega) tokenRep.bound];exact tokenRep.terminator
  have words (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_register_push_caller_word .ax (by decide) ss lower upper lo hi
  let frozen := {before.bus.machine.arch with memory:=final.bus.machine.arch.memory}
  have frame : FullImageScratchFrame before.bus.machine.arch frozen 2 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro point outside
    change final.bus.machine.arch.memory point=before.bus.machine.arch.memory point
    rw [arch]
    apply fullImage_register_push_byte_frame .ax (by decide) ss lower upper
    rcases outside with lo | hi
    · left;omega
    · right;exact hi
  have keyboardPost : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor :=
    (keyboard.scratch_frame frame lower rfl).memory_frame rfl
  obtain ⟨naturalQueue,naturalCursor⟩ := fullCompile_intern_append_push_prefetch profiles compiled pre.projection.nativeCode cs found entry cursor
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+1) := by rw [arch];change before.bus.machine.arch.ip+1=_;rw [entry];exact BitVec.ofNat_add_ofNat target 1
  have naturalOffset : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1+(if target%2=0 then 1 else 0)) := by
    rw [naturalCursor,ip]
    by_cases even : target%2=0 <;> simp only [even,ite_true,ite_false]
    · exact BitVec.ofNat_add_ofNat (target+1) 1
    · exact BitVec.add_zero _
  refine ⟨final,event,rfl,run,cpu,core,bios,arch,?_,?_,segments,?_,resources,tokenPost,words,ip,naturalQueue,naturalOffset,postReady,keyboardPost⟩
  · rw [arch];rfl
  · intro reg distinct;rw [arch];simp [SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.setMemory,SectorLisp.X86.storeWord,distinct]
  · rw [arch];rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_push_source_events
