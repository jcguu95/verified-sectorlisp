import SlispCompiler.Correctness.FullImageKeyboardKeyReadEvents
import SlispCompiler.Correctness.FullImageKeyboardCursorControl
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Key RAM MOV transports original data-view token and actual caller/queue control.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_key_read_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {source : ArchitecturalState} {scratch : Nat} {token : List Byte} {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ds : before.bus.machine.arch.segments .ds=fullImageKeyboardQueueSegment)
    (entry : before.bus.machine.arch.ip=8) (next : before.bus.machine.prefetch.nextOffset=8)
    (pointer : before.bus.machine.arch.regs .di=keyboardCursor) (available : world.keys=key::remaining)
    (tokenRep : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source before.bus.machine.arch.memory) scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final=fullImageKeyboardKeyReadReturned profiles before ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.mov (.reg .ax) (.memory (SectorLisp.X86.eaOfCode 5 0 false))) 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=10 ∧ final.bus.machine.arch.regs .ax=key.word ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=10 ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source final.bus.machine.arch.memory) scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  let final := fullImageKeyboardKeyReadReturned profiles before
  have run := fullImage_keyboard_key_read_event_step profiles haltProfile waitProfile keyboard.code cs platform quiet next
  obtain ⟨arch,queue,cursor,di,regs,segments,memory,flags,ip⟩ := fullImage_keyboard_key_read_returned_frame profiles before
  have actual : final.bus.machine.arch=SectorLisp.X86.execute (.mov (.reg .ax) (.memory (SectorLisp.X86.eaOfCode 5 0 false))) 2 before.bus.machine.arch :=
    arch.trans (fullImage_keyboard_key_read_arch before.bus.machine.arch)
  have decoded := fullImage_keyboard_queue_loaded_site_decode .key keyboard.code cs entry
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [actual]
    exact ⟨_,_,decoded,.base false (.base (.base (.core (.mov (.reg .ax) (.memory (SectorLisp.X86.eaOfCode 5 0 false)))))) 2 before.bus.machine.arch⟩
  have finalIp : final.bus.machine.arch.ip=10 := by rw [ip,entry];rfl
  have value : fullImageKeyboardKeyReadValue before.bus.machine.arch=key.word := by
    have queueWord := keyboard.queue.2.2.2 0 key (by rw [available];rfl)
    change SectorLisp.X86.read16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di+0))=key.word
    rw [ds,pointer]
    exact queueWord
  have tokenPost : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source final.bus.machine.arch.memory) scratch token := by
    rw [memory];exact tokenRep
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have ready := fullImage_keyboard_key_read_returned_ready profiles before quiet.toNativeReady
  exact ⟨final,_,run,core,rfl,actual,finalIp,di.trans value,regs,segments,memory,flags,queue,cursor,tokenPost,words,
    ready.fresh queue (cursor.trans finalIp.symm),keyboard.memory_frame memory⟩

theorem fullImage_keyboard_prefix_key_read_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {scratch : Nat} {token : List Byte} {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (ds : before.bus.machine.arch.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=0) (available : world.keys=key::remaining)
    (lower : 6≤(before.bus.machine.arch.regs .sp).toNat) (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=6 ∧ SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=fullImageKeyboardKey (fullImageKeyboardPrivateDs before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=10 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      final.bus.machine.arch.regs .di=keyboardCursor ∧ final.bus.machine.arch.regs .ax=key.word ∧
      final.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment ∧ final.bus.machine.arch.segments .ds=fullImageKeyboardQueueSegment ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory before.bus.machine.arch final.bus.machine.arch.memory) scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨one,events,run,number,core,arch,ip,sp,pointer,cs1,ds1,token1,words1,quiet1,keyboard1⟩ :=
    fullImage_keyboard_prefix_cursor_control world profiles haltProfile waitProfile keyboard cs ss ds entry lower upper tokenRep high platform quiet
  obtain ⟨final,event,step,core6,_,actual,ip6,ax6,regs,segments,_,_,_,_,token5,words5,quiet5,keyboard5⟩ :=
    fullImage_keyboard_key_read_control world profiles haltProfile waitProfile keyboard1 cs1 ds1 ip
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
  have combinedCore : SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch := by
    have append {n : Nat} {a b c : ArchitecturalState} (first : SectorLisp.X86.ArchitectureCore.Steps n a b)
        (last : SectorLisp.X86.ArchitectureCore.Step b c) : SectorLisp.X86.ArchitectureCore.Steps (n+1) a c := by
      induction first with
      | zero => exact .succ last (.zero _)
      | succ first rest ih => exact .succ first (ih last)
    exact append core core6
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) :=
    (words5 offset).trans (words1 offset above)
  exact ⟨final,events++[event],combined,by simp only [List.length_append,List.length_singleton,number],combinedCore,
    by rw [actual,arch];rfl,ip6,(regs .sp (by decide)).trans sp,(regs .di (by decide)).trans pointer,ax6,
    by rw [segments];exact cs1,by rw [segments];exact ds1,token5,words,(quiet1.toNativeReady.trans quiet5.toNativeReady).fresh quiet5.queue quiet5.cursor,keyboard5⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_prefix_key_read_control
