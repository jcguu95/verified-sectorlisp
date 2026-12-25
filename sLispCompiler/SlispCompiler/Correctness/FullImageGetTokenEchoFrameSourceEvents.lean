import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenEchoCrFrameSourceEvents
import SlispCompiler.Correctness.FullImagePutCharacterExecutionBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- All-byte echo preserves exact characterRequests, actual caller and any token.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_echo_frame_source_events
    (queued auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve scratch : Nat} {cache keyboardCursor : Word}
    {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (high : 32768≤scratch) (covered : 6≤reserve) (entry : before.bus.machine.arch.ip=149)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 13 else 7) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 13 else 7) before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .dx=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 0x0e0a else (SectorLisp.X86.putCharRequestState before.bus.machine.arch).regs .ax) ∧
      (∀ reg,reg≠.ax → reg≠.dx → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)} keyboardCursor ∧
      FullImageEchoMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  by_cases cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13
  · have requests : AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch)
        (SectorLisp.X86.readByteReg before.bus.machine.arch .al)=
        [SectorLisp.X86.teletypeRequest before.bus.machine.arch,{SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}] := by
      unfold AssemblyPrinter.characterRequests;rw [ite_eq_left cr];rfl
    have actual := fullCompile_getToken_echo_cr_frame_source_events queued auxiliary world profiles haltProfile waitProfile compiled pre keyboard tokenRep high covered entry
      cr upper queue cursor platform ready
    rw [requests]
    simpa only [cr,ite_true,List.map_cons,List.map_nil] using actual
  · have requests : AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch)
        (SectorLisp.X86.readByteReg before.bus.machine.arch .al)=[SectorLisp.X86.teletypeRequest before.bus.machine.arch] := by
      unfold AssemblyPrinter.characterRequests;rw [ite_eq_right cr];rfl
    have actual := fullCompile_getToken_echo_single_frame_source_events queued world profiles haltProfile waitProfile compiled pre keyboard tokenRep high covered entry
      cr upper queue cursor platform ready
    rw [requests]
    simpa only [cr,ite_false,List.map_cons,List.map_nil] using actual
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_echo_frame_source_events
