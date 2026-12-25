import SlispCompiler.Correctness.FullImagePutCharRequestAnyCacheViewEvents
import SlispCompiler.Correctness.FullImagePutCharInterruptCacheViewEvents
import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- The actual interrupt scratch frame preserves any high token prefix.
   Aided by Muse Spark and Codex. -/
theorem FullImageScratchFrame.token_prefix
    {before final : ArchitecturalState} {used scratch : Nat} {token : List Byte}
    (frame : FullImageScratchFrame before final used)
    (rep : SectorLisp.X86.TokenPrefixRep before scratch token)
    (ds : before.segments .ds=0x7c0) (high : 32768≤scratch)
    (upper : (before.regs .sp).toNat+1<32768) :
    SectorLisp.X86.TokenPrefixRep final scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  have point : (SectorLisp.X86.physical (before.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
    rw [ds,SectorLisp.X86.physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := rep.bound
    omega
  rw [frame.segments,frame.bytes _ (Or.inr (by rw [point];omega))]
  exact rep.bytes i inside

/- Any byte, including CR, executes the real first teletype service from
   fresh or naturally queued B4 without changing the actual BP cache. -/
theorem fullCompile_getToken_echo_request_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve scratch : Nat} {cache keyboardCursor : Word}
    {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (high : 32768≤scratch) (covered : 6≤reserve) (entry : before.bus.machine.arch.ip=149)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
        [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] ∧
      final.bus.machine.arch.ip=153 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al ∧
      final.bus.machine.arch.regs .ax=(SectorLisp.X86.putCharRequestState before.bus.machine.arch).regs .ax ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]} keyboardCursor ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨requested,rEvent,rRun,_,_,rBios,rArch,rIp,rAh,rAl,rRequest,rRegs,rSegments,rMemory,_,rPre,rWords,rQueue,rCursor,rReady⟩ :=
    fullCompile_put_char_request_any_cache_view_events queued world profiles haltProfile waitProfile compiled pre entry platform queue cursor ready
  obtain ⟨final,iEvents,iRun,_,_,iBios,_,iIp,iRegs,_,_,iPre,iFrame,iWords,iQuiet,_⟩ :=
    fullCompile_put_char_interrupt_cache_view_events world profiles haltProfile waitProfile compiled rPre
      (keyboard.stub.memory_frame rMemory) rIp rAh covered platform {rReady with inputs:=rfl} rQueue rCursor
  have requestedToken : SectorLisp.X86.TokenPrefixRep requested.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [rMemory,rSegments];exact tokenRep.bytes i inside
  have ds : requested.bus.machine.arch.segments .ds=0x7c0 := by
    rw [rSegments];exact pre.representation.runtime.evaluation.heap.ds
  have upper : (requested.bus.machine.arch.regs .sp).toNat+1<32768 := by
    rw [rRegs .sp (by decide)];exact pre.room.upper
  have finalToken := iFrame.token_prefix requestedToken ds high upper
  have finalKeyboard := (keyboard.memory_frame rMemory).scratch_frame (after :=
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest requested.bus.machine.arch]})
      iFrame (by have lower : 512+reserve≤(requested.bus.machine.arch.regs .sp).toNat := rPre.room.lower;omega) rfl
  rw [rRequest] at iBios finalKeyboard
  have combined := SectorLisp.X86.bios_execution_append rBios iBios
  simp only [List.nil_append] at combined
  have al : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    unfold SectorLisp.X86.readByteReg;rw [iRegs];exact rAl
  exact ⟨final,rEvent::iEvents,.next rRun iRun,SectorLisp.X86.bios_execution_steps combined,combined,iIp,al,(congrFun iRegs .ax).trans (congrArg (fun st : ArchitecturalState => st.regs .ax) rArch),
    fun reg notAx => (congrFun iRegs reg).trans (rRegs reg notAx),iPre,finalToken,
    fun offset above bound => (iWords offset (by rw [rRegs .sp (by decide)];exact above) bound).trans (rWords offset),
    finalKeyboard,{iQuiet with inputs:=iQuiet.inputs.trans rReady.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageScratchFrame.token_prefix
#print axioms SlispCompiler.Correctness.fullCompile_getToken_echo_request_source_events
