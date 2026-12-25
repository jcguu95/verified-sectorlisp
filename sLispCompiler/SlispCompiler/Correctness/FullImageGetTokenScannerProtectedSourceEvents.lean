/- Ordinary scanner LOOK at any represented prefix, with its actual natural
   keyboard queue and live upper words. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenNonspaceLookProtectedSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenWhitespaceLookProtectedSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_getToken_scanner_protected_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536)
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.bus.machine.arch.regs .di).toNat)
    (safe : (before.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (belowBoundary : (before.bus.machine.arch.regs .di).toNat<65532)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x88] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 21=.ok next ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps
        (if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 4 else 9)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution
        (if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 4 else 9)
        before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 next ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch
        (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) token) ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16
        (scratch+(SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) token).length) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      (32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat →
        (BitVec.ofNat 8 (final.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → reg≠.ax → reg≠.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      final.bus.machine.prefetch.bytes=
        (if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then [] else if target%2=0 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16
        (next+(if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 0 else if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  by_cases space : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32
  · obtain ⟨next,final,events,returned,run,arch,bios,ip,post,tokenPost,di,pending,regs,words,buffer,boundary,quiet,native,stubPost,keyboardPost⟩ :=
      fullCompile_getToken_whitespace_look_protected_source_events queued world profiles haltProfile waitProfile compiled pre keyboard stub
        found entry tokenRep destination space queue cursor oddQueued platform ready
    refine ⟨next,final,events,returned,run,?_,?_,ip,post,?_,?_,pending,?_,?_,?_,buffer,boundary,?_,?_,native,stubPost,keyboardPost⟩
    · simpa only [ite_eq_left space] using arch
    · simpa only [ite_eq_left space] using bios
    · simpa only [SectorLisp.X86.appendTokenByte,ite_eq_left space] using tokenPost
    · simpa only [SectorLisp.X86.appendTokenByte,ite_eq_left space] using di
    · intro nonspace;omega
    · intro reg _ notAx _;exact regs reg notAx
    · intro offset _;exact words offset
    · simpa only [ite_eq_left space] using quiet.queue
    · simpa only [ite_eq_left space,Nat.add_zero,ip] using quiet.cursor
  · have nonspace : 32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat := by omega
    obtain ⟨final,events,returned,run,arch,bios,ip,post,tokenPost,di,pending,saved,regs,words,queuePost,cursorPost,buffer,boundary,native,stubPost,keyboardPost⟩ :=
      fullCompile_getToken_nonspace_look_protected_source_events queued world profiles haltProfile waitProfile compiled pre keyboard stub
        found entry tokenRep destination room heapScratch safe belowBoundary nonspace queue cursor oddQueued platform ready
    refine ⟨target+26,final,events,returned,run,?_,?_,ip,post,?_,?_,pending,(fun _ => saved),regs,words,buffer,boundary,?_,?_,native,stubPost,keyboardPost⟩
    · simpa only [ite_eq_right space] using arch
    · simpa only [ite_eq_right space] using bios
    · simpa only [SectorLisp.X86.appendTokenByte,ite_eq_right space] using tokenPost
    · simpa only [SectorLisp.X86.appendTokenByte,ite_eq_right space,List.length_append,List.length_singleton,Nat.add_assoc] using di
    · simpa only [ite_eq_right space] using queuePost
    · simpa only [ite_eq_right space] using cursorPost
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_scanner_protected_source_events
