import SlispCompiler.Correctness.FullImageKeyboardCursorStoreFrames
import SlispCompiler.Correctness.FullImageKeyboardAdvanceControl
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual cursor write transports original token/caller RAM and remaining queue.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_cursor_store_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {source : ArchitecturalState} {scratch : Nat} {token : List Byte} {keyboardCursor : Word}
    {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ds : before.bus.machine.arch.segments .ds=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (sourceDs : source.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=12) (next : before.bus.machine.prefetch.nextOffset=12)
    (pointer : before.bus.machine.arch.regs .di=keyboardCursor+2) (available : world.keys=key::remaining)
    (tokenRep : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source before.bus.machine.arch.memory) scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final=fullImageKeyboardCursorStoreReturned profiles before ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.mov (.memory (SectorLisp.X86.eaOfCode 6 256 true)) (.reg .di)) 4 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=16 ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.arch.memory=fullImageKeyboardCursorStoreWorld before.bus.machine.arch ∧
      SectorLisp.X86.read16 final.bus.machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 256)=keyboardCursor+2 ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=16 ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source final.bus.machine.arch.memory) scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) := by
  let final := fullImageKeyboardCursorStoreReturned profiles before
  have run := fullImage_keyboard_cursor_store_event_step profiles haltProfile waitProfile keyboard.code cs platform quiet next
  obtain ⟨arch,queue,cursor,regs,segments,memory,flags,ip⟩ := fullImage_keyboard_cursor_store_returned_frame profiles before
  have actual := arch.trans (fullImage_keyboard_cursor_store_arch before.bus.machine.arch)
  have decoded := fullImage_keyboard_queue_loaded_site_decode .saveCursor keyboard.code cs entry
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [actual]
    exact ⟨_,_,decoded,.base false (.base (.base (.core (.mov (.memory (SectorLisp.X86.eaOfCode 6 256 true)) (.reg .di))))) 4 before.bus.machine.arch⟩
  have finalIp : final.bus.machine.arch.ip=16 := by rw [ip,entry];rfl
  have tokenPost : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source final.bus.machine.arch.memory) scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    have bound : scratch+i<65536 := by have h:=tokenRep.bound;omega
    have point : (SectorLisp.X86.physical (source.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
      rw [sourceDs,SectorLisp.X86.physical_boot_toNat];simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.add_assoc]
    change final.bus.machine.arch.memory (SectorLisp.X86.physical (source.segments .ds) (BitVec.ofNat 16 (scratch+i)))=token[i]
    rw [memory,fullImage_keyboard_cursor_store_world_outside ds _ (Or.inl (by rw [point];omega))]
    exact tokenRep.bytes i inside
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have point : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,SectorLisp.X86.physical_boot_toNat]
    have upper := offset.isLt
    have nextPoint := SectorLisp.X86.address_next_toNat (show (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) offset).toNat+1<1048576 by rw [point];omega)
    unfold SectorLisp.X86.loadWord
    rw [segments,memory]
    exact fullImage_keyboard_cursor_store_word_outside ds _ (Or.inl (by rw [point];omega)) (Or.inl (by rw [nextPoint,point];omega))
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) :=
    (keyboard.cursor_store ds pointer available).memory_frame memory
  have ready := fullImage_keyboard_cursor_store_returned_ready profiles before quiet.toNativeReady
  exact ⟨final,_,run,core,rfl,actual,finalIp,regs,segments,flags,memory,finalKeyboard.queue.1,queue,cursor,tokenPost,words,
    ready.fresh queue (cursor.trans finalIp.symm),finalKeyboard⟩

theorem fullImage_keyboard_prefix_cursor_store_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {scratch : Nat} {token : List Byte} {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (ds : before.bus.machine.arch.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=0) (available : world.keys=key::remaining) (bx : before.bus.machine.arch.regs .bx=2)
    (lower : 6≤(before.bus.machine.arch.regs .sp).toNat) (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=8 ∧ SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=fullImageKeyboardSaveCursor (fullImageKeyboardPrivateDs before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=16 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      final.bus.machine.arch.regs .di=keyboardCursor+2 ∧ final.bus.machine.arch.regs .ax=key.word ∧
      final.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment ∧ final.bus.machine.arch.segments .ds=fullImageKeyboardQueueSegment ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory before.bus.machine.arch final.bus.machine.arch.memory) scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) := by
  obtain ⟨one,events,run,number,core,arch,ip,sp,pointer,keyValue,cs1,ds1,token1,words1,quiet1,keyboard1⟩ :=
    fullImage_keyboard_prefix_advance_control world profiles haltProfile waitProfile keyboard cs ss ds entry available bx lower upper tokenRep high platform quiet
  have ss1 : one.bus.machine.arch.segments .ss=0x7c0 := by rw [arch];exact ss
  obtain ⟨final,event,step,core8,_,actual,ip8,regs,segments,_,_,_,_,_,token8,words8,quiet8,keyboard8⟩ :=
    fullImage_keyboard_cursor_store_control world profiles haltProfile waitProfile keyboard1 cs1 ds1 ss1 ds ip
      (quiet1.cursor.trans ip) pointer available token1 platform {quiet1 with inputs:=rfl}
  have combined : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (events++[event]) (.ordinary final) := by
    have append {a b c : RunControl.GlobalState Memory} {trace : List RunControl.Event}
        (first : RunControl.Steps environment profiles haltProfile waitProfile a trace b)
        (last : RunControl.Step environment profiles haltProfile waitProfile b event c) :
        RunControl.Steps environment profiles haltProfile waitProfile a (trace++[event]) c := by
      induction first with
      | refl => exact .next last (.refl _)
      | next first tail ih => exact .next first (ih last)
    exact append run step
  have combinedCore : SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch := by
    have append {n : Nat} {a b c : ArchitecturalState} (first : SectorLisp.X86.ArchitectureCore.Steps n a b)
        (last : SectorLisp.X86.ArchitectureCore.Step b c) : SectorLisp.X86.ArchitectureCore.Steps (n+1) a c := by
      induction first with
      | zero => exact .succ last (.zero _)
      | succ first rest ih => exact .succ first (ih last)
    exact append core core8
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) := (words8 offset).trans (words1 offset above)
  exact ⟨final,events++[event],combined,by simp only [List.length_append,List.length_singleton,number],combinedCore,
    by rw [actual,arch];rfl,ip8,by rw [regs];exact sp,by rw [regs];exact pointer,by rw [regs];exact keyValue,
    by rw [segments];exact cs1,by rw [segments];exact ds1,token8,words,
    (quiet1.toNativeReady.trans quiet8.toNativeReady).fresh quiet8.queue quiet8.cursor,keyboard8⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_prefix_cursor_store_control
