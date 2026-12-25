import SlispCompiler.Correctness.FullImageListRecursiveCallWindows
import SlispCompiler.Correctness.FullImageNativeNearCallScratchToken
import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Real295 CALL185 and299 CALL288, both genuine fresh/queued E8 entries.
   The actual source token/NUL, caller, BIOS world and resources survive.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_recursive_call_literal
    {text : String} {image : Image} {before : SectorLisp.X86.State} {site callee : Nat}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image before)
    (sites : site=295 ∧ callee=185 ∨ site=299 ∧ callee=288) :
    NativeSourceLiteralLoaded image before site ([0xe8]++relativeBytes callee (site+3)) := by
  have window := fullCompile_listRecursiveCall_originalWindow compiled loaded
  rcases sites with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have literal : [0xe8]++relativeBytes 185 (295+3)=[0xe8,0x8f,0xff] := by decide
    intro i byte selected
    have inside : i<3 := by
      have h := (List.getElem?_eq_some_iff.mp selected).1
      simpa only [literal,List.length_map,List.length_cons,List.length_nil] using h
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl | rfl | rfl
    all_goals simp only [literal,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ] at selected
    all_goals cases selected
    · exact (window 0 (by decide)).trans (by decide)
    · exact (window 1 (by decide)).trans (by decide)
    · exact (window 2 (by decide)).trans (by decide)
  · have literal : [0xe8]++relativeBytes 288 (299+3)=[0xe8,0xf2,0xff] := by decide
    intro i byte selected
    have inside : i<3 := by
      have h := (List.getElem?_eq_some_iff.mp selected).1
      simpa only [literal,List.length_map,List.length_cons,List.length_nil] using h
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl | rfl | rfl
    all_goals simp only [literal,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ] at selected
    all_goals cases selected
    · exact (window 4 (by decide)).trans (by decide)
    · exact (window 5 (by decide)).trans (by decide)
    · exact (window 6 (by decide)).trans (by decide)

theorem fullCompile_list_recursive_call_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve site callee scratch : Nat}
    {token : List Byte} {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 2+childReserve≤reserve) (sites : site=295 ∧ callee=185 ∨ site=299 ∧ callee=288)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch site callee ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 callee ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (site+3) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have literal := fullCompile_list_recursive_call_literal compiled pre.runtimeWrites sites
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bound : site+3≤65536 := by rcases sites with h|h <;> omega
  have odd : queued=true → site%2=1 := by intro _;rcases sites with h|h <;> rcases h with ⟨rfl,_⟩ <;> decide
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,sp,saved,finalQueue,finalCursor,worldFrame,inputs,resources,words,finalQuiet⟩ :=
    fullImage_native_call_live_execution_resource_bios_events queued world profiles haltProfile waitProfile compiled pre covered
      literal pre.codeSegment fixed bound entry queue cursor odd platform ready
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have tokenFinal : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    rw [arch];exact fullImage_native_near_call_scratch_token ss ds lower pre.room.upper high tokenRep
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have keyboardStored := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
    (value:=(BitVec.ofNat 16 (site+3) : Word)) ss (by rw [offset];have := pre.room.upper;omega)
  have keyboardFinal : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor :=
    keyboardStored.memory_frame (by rw [arch];rfl)
  have identity : FullImageKeyboardMemoryFrame before.bus.machine.arch before.bus.machine.arch := ⟨rfl,fun _ _ _ => rfl⟩
  have frame := identity.source_call arch ss lower rfl
  have registers : ∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch];exact (native_nearCall_state_frame before.bus.machine.arch site callee).2.2.2.2.1
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  exact ⟨final,events,run,cpu,core,bios,arch,ip,sp,saved,registers,flags,resources,tokenFinal,keyboardFinal,
    frame.buffer_word pre,frame.stack_boundary_word pre,words,finalQuiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_recursive_call_literal
#print axioms SlispCompiler.Correctness.fullCompile_list_recursive_call_source_events
