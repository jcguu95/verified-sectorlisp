import SlispCompiler.Correctness.FullImageRead21SourceKeyboardInterruptEntry
import SlispCompiler.Correctness.FullImageKeyboardHandlerControl
import SlispCompiler.Correctness.FullImageKeyboardQueueCallPre
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original compiler INT16, actual handler and dynamic IRET have one endpoint
for control events, architecture, resources and BIOS observation.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read21_source_keyboard_decode
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : ArchitecturalState} {target limit reserve : Nat}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (found : lookupLabel image.labels 21=.ok target) (entry : st.ip=BitVec.ofNat 16 (target+2)) :
    SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch st)=some (.interrupt 0x16,2) := by
  obtain ⟨actual,echo,actualFound,_,base,whole⟩ := fullCompile_read21_keyboard_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image st target
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++ relativeBytes echo (target+9)) :=
    NativeSourceLiteralLoaded.of_code base whole pre.nativeCode
  have byte0 := literal 2 0xcd (by simp)
  have byte1 := literal 3 0x16 (by simp)
  rw [←pre.codeSegment] at byte0 byte1
  have fetched : (SectorLisp.X86.fetch st).take 2=[0xcd,0x16] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry,BitVec.ofNat_add_ofNat (target+2) 0,BitVec.ofNat_add_ofNat (target+2) 1]
    simp only [Nat.add_zero,byte0,show target+2+1=target+3 by omega,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode
      ([0xcd,0x16]++(SectorLisp.X86.fetch st).drop 2)=some (.interrupt 0x16,2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact decoded

theorem fullCompile_read21_source_keyboard_return
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 21=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+2))
    (available : world.keys=key::remaining) (function : SectorLisp.X86.readByteReg before.bus.machine.arch .ah=0)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (high : 32768≤scratch) (covered : 12≤reserve)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xcd] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if queued then 1 else 0)))
    (alignment : queued=decide ((target+2)%2=1))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=21 ∧ SectorLisp.X86.ArchitectureCore.Steps 12 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=fullImageKeyboardQueueReturned before.bus.machine.arch (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) ∧
      SectorLisp.X86.BiosExecution 12 before.bus.machine.arch final.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.regs .ax=key.word ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.inputs=before.inputs ∧ FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) := by
  obtain ⟨handler,events1,run1,number1,core1,arch1,cs1,ip1,sp1,regs1,_,token1,words1,quiet1,_,keyboard1⟩ :=
    fullCompile_read21_source_keyboard_interrupt_entry queued world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry tokenRep high (by omega) queue cursor alignment platform ready
  have layout := fullImage_read21_interrupt_layout compiled pre (show 6≤reserve by omega)
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have ss1 : handler.bus.machine.arch.segments .ss=0x7c0 := by rw [arch1];exact layout.ss
  have ds1 : handler.bus.machine.arch.segments .ds=0x7c0 := by rw [arch1];exact ds
  have spNat : (handler.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-6 := by
    rw [sp1];exact SectorLisp.X86.word_decrement_toNat _ 6 (by have lower:=pre.room.lower;omega)
  have lower : 6≤(handler.bus.machine.arch.regs .sp).toNat := by rw [spNat];have lower:=pre.room.lower;omega
  have upper : (handler.bus.machine.arch.regs .sp).toNat+1<32768 := by rw [spNat];have upper:=pre.room.upper;omega
  have bx1 : handler.bus.machine.arch.regs .bx=2 := (regs1 .bx (by decide)).trans pre.bx
  obtain ⟨final,events2,run2,number2,core2,arch2,_,_,ax2,_,_,queue2,cursor2,_,token2,words2,inputs2,keyboard2⟩ :=
    fullImage_keyboard_handler_control world profiles haltProfile waitProfile keyboard1 cs1 ss1 ds1 ip1 available bx1
      lower upper token1 high platform {quiet1 with inputs:=rfl}
  have combined : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (events1++events2) (.ordinary final) := by
    have append {a b c : RunControl.GlobalState Memory} {firstEvents lastEvents : List RunControl.Event}
        (first : RunControl.Steps environment profiles haltProfile waitProfile a firstEvents b)
        (last : RunControl.Steps environment profiles haltProfile waitProfile b lastEvents c) :
        RunControl.Steps environment profiles haltProfile waitProfile a (firstEvents++lastEvents) c := by
      induction first with
      | refl => exact last
      | next first tail ih => exact .next first (ih last)
    exact append run1 run2
  have combinedCore : SectorLisp.X86.ArchitectureCore.Steps 12 before.bus.machine.arch final.bus.machine.arch :=
    .succ core1 core2
  have actual : final.bus.machine.arch=fullImageKeyboardQueueReturned before.bus.machine.arch (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) := by
    rw [arch2,arch1];rfl
  have decoded := fullCompile_read21_source_keyboard_decode compiled pre found entry
  have valid := SectorLisp.X86.flags_encode_decode before.bus.machine.arch.flags
  have serviced := fullImage_keyboard_queue_execution_return compiled pre covered decoded valid keyboard.code keyboard.vector keyboard.queue available function
  have frame := fullImage_keyboard_queue_state_frame decoded valid keyboard.code keyboard.vector keyboard.queue layout available function pre.bx
  have control := fullImage_keyboard_queue_control_return decoded valid keyboard.code keyboard.vector keyboard.queue layout available function
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) :=
    (words2 offset (by rw [spNat];omega)).trans (words1 offset above)
  exact ⟨final,events1++events2,combined,by simp only [List.length_append,number1,number2],combinedCore,actual,
    by rw [actual];exact serviced.1,by rw [actual];exact serviced.2.1,
    by rw [actual];exact control.2.1,by rw [actual];exact frame.segments,
    by rw [actual];exact frame.registers,ax2,by rw [actual];exact frame.flags,
    queue2,cursor2,token2,words,inputs2.trans quiet1.inputs,keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_decode
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_return
