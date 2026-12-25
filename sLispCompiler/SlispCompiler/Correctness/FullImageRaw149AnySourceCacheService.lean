import SlispCompiler.Correctness.FullImagePutCharRequestAnyCacheViewEvents
import SlispCompiler.Correctness.FullImagePutCharInterruptCacheViewEvents
import SlispCompiler.Correctness.FullImagePutCharacterExecutionBiosEvents
import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Current raw149 through its actual first INT10/IRET service. Original BP is
only a declared resource view; the changing AX does not change source cache.
aided by Muse Spark and Codex. -/
theorem fullCompile_raw149_any_source_cache_service (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve scratch : Nat} {cache keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (covered : 6≤reserve) (entry : before.bus.machine.arch.ip=149)
    (platform : environment.platform=OperandBus.ramPlatform)
    (queueIn : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursorIn : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (quiet : FullImageNativeEventReady before before) :
    ∃ requested final requestEvent serviceEvents,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) requestEvent (.ordinary requested) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary requested) serviceEvents (.ordinary final) ∧
      serviceEvents.length=11 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (requestEvent::serviceEvents) (.ordinary final) ∧
      (requestEvent::serviceEvents).length=12 ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
        [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] ∧
      final.bus.machine.arch=fullImageTeletypeReturned (SectorLisp.X86.putCharRequestState before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=153 ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (0x0e00+(SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat) ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      FullImageScratchFrame before.bus.machine.arch final.bus.machine.arch 6 ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]} keyboardCursor := by
  obtain ⟨requested,event1,run1,cpu1,core1,bios1,arch1,ip1,ah1,al1,request1,regs1,segments1,memory1,flags1,pre1,
    words1,queue1,cursor1,ready1⟩ :=
    fullCompile_put_char_request_any_cache_view_events queued world profiles haltProfile waitProfile compiled pre entry platform queueIn cursorIn quiet
  obtain ⟨final,events2,run2,length2,core2,bios2,arch2,ip2,regs2,segments2,flags2,pre2,scratch2,words2,quiet2,stub2⟩ :=
    fullCompile_put_char_interrupt_cache_view_events world profiles haltProfile waitProfile compiled pre1
      (keyboard.stub.memory_frame memory1) ip1 ah1 covered platform {ready1 with inputs:=rfl} queue1 cursor1
  have regs (reg : SectorLisp.X86.Reg) (apart : reg≠.ax) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (congrFun regs2 reg).trans (regs1 reg apart)
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := segments2.trans segments1
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := flags2.trans flags1
  have frame : FullImageScratchFrame before.bus.machine.arch final.bus.machine.arch 6 := by
    refine ⟨regs .cx (by decide),regs .bp (by decide),regs .sp (by decide),regs .bx (by decide),segments,
      congrArg (fun f : Flags => f.direction) flags,?_⟩
    intro point outside
    exact (scratch2.bytes point (by rw [regs1 .sp (by decide)];exact outside)).trans (congrFun memory1 point)
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have upper : (before.bus.machine.arch.regs .sp).toNat+1<32768 := pre.room.upper
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    have bound : scratch+i<65536 := by have h:=tokenRep.bound;omega
    have point : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
      rw [ds,SectorLisp.X86.physical_boot_toNat];simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.add_assoc]
    rw [segments,frame.bytes _ (Or.inr (by rw [point];omega))];exact tokenRep.bytes i inside
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    unfold SectorLisp.X86.loadWord SectorLisp.X86.read16
    rw [segments]
    have point : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) 0xfffe).toNat=97278 := by rw [ds];decide
    have next : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) 0xfffe+1).toNat=97279 := by rw [ds];decide
    rw [frame.bytes _ (Or.inr (by rw [point];omega)),frame.bytes _ (Or.inr (by rw [next];omega))]
  have lower : 6≤(before.bus.machine.arch.regs .sp).toNat := by
    have h : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.room.lower;omega
  have keyboardFinal := keyboard.scratch_frame frame lower (after:={world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}) rfl
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
      [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] := by
    rw [request1] at bios2
    exact .cpu cpu1 bios2
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words2 offset (by rw [regs1 .sp (by decide)];exact above) bounded).trans (words1 offset)
  exact ⟨requested,final,event1,events2,run1,run2,length2,.next run1 run2,by simp only [List.length_cons,length2],
    SectorLisp.X86.bios_execution_steps bios,bios,by rw [arch2,arch1],ip2,
    by rw [regs2,arch1];exact fullImage_put_char_request_ax_word _,regs,segments,flags,pre2,frame,tokenPost,boundary,callers,
    {quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},keyboardFinal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_raw149_any_source_cache_service
