/- Exact original scanToken result and tail metadata at the actual appended
   keyboard entry, with ordinary source traces. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenClassifiedFiniteSourceScan
import SectorLisp.X86.TokenScanTailSemantics
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem FullImageTokenKeyboardDomain.original_classified_scan_source_events
    (queued auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {world : SectorLisp.X86.BiosWorld} {cursor : Word} {accumulated : List Byte}
    {keys : List SectorLisp.X86.BiosKey} {result : SectorLisp.X86.TokenScanResult}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before.bus.machine.arch limit reserve target scratch world cursor
      (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) accumulated) keys.length)
    (input : world.keys=keys)
    (observed : SectorLisp.X86.scanToken (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) accumulated keys=some result)
    (shape : FullImageTokenClassifiedPrefix (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
      (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) accumulated))
    (savedCharacter : 32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat →
      (BitVec.ofNat 8 (before.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (prefetchCursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    let afterWorld := {world with keys:=result.remaining,teletype:=world.teletype++fullImageSourceScanRequests keys result.consumed}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=result.cache.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (fullImageSourceScanEvents keys result.consumed) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch result.token ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧
      final.bus.machine.arch.regs .bp=result.cache.word ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      0<result.token.length ∧ keys[result.consumed-1]?=some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+result.token.length) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ result.token=[40]) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ result.token=[41]) := by
  dsimp only
  have shifted : scanTokenReady (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
      (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) accumulated) keys=some result := by
    rw [scanTokenReady_source];exact observed
  obtain ⟨final,events,count,finalCursor,run,core,bios,resources,keyboard,tokenOut,ip,sp,dl,bp,buffer,boundary,words,quiet,diExact,opening,closing⟩ :=
    domain.scan_classified_source_events queued auxiliary profiles haltProfile waitProfile compiled input shifted shape savedCharacter queue prefetchCursor oddQueued platform ready
  have consumed := SectorLisp.X86.scan_token_consumed observed
  exact ⟨final,events,count,finalCursor,run,core,bios,resources,keyboard,tokenOut,ip,sp,dl,bp,buffer,boundary,words,quiet,
    SectorLisp.X86.scan_token_nonempty observed,SectorLisp.X86.scan_token_last_key observed,consumed.1,consumed.2.1,consumed.2.2,diExact,opening,closing⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.original_classified_scan_source_events
