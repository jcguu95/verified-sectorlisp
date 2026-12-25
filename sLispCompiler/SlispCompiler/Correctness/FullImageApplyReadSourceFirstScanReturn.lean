/- The original finite READ source certificate determines an actual first
   token scan; no supplied scan success or execution history. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplyReadSourceFiniteTokenReturn
import SlispCompiler.Correctness.FullImageReadSourceTokenSemanticResult
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

theorem fullImage_read_source_first_scan_exists
    {policy : AssemblyConcrete.StackPolicy} {limit reserve symbol : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr}
    {events : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output result events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read) :
    ∃ scan : SectorLisp.X86.TokenScanResult,
      SectorLisp.X86.scanToken (AssemblyConcrete.readerInput input).pending [] input.eval.world.keys=some scan := by
  cases source with
  | resolve actual lookup child => rw [kind] at actual;cases actual
  | eq actual fields tailFields => rw [kind] at actual;cases actual
  | cons actual fields tailFields capacity => rw [kind] at actual;cases actual
  | atom actual fields => rw [kind] at actual;cases actual
  | car actual fields object => rw [kind] at actual;cases actual
  | cdr actual fields object => rw [kind] at actual;cases actual
  | read actual fields fits bounds =>
    obtain ⟨budget,certificate,covered⟩ := fits
    cases certificate with
    | realized fetched reader =>
      cases reader with
      | token originalScan object => exact ⟨_,originalScan⟩
  | print actual fields fits => rw [kind] at actual;cases actual

theorem fullCompile_apply_read_source_first_scan_return
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {keyboardCursor : Word}
    {localEnvironment arguments value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (nativeReserve : 15906≤reserve)
    (bufferRoom : 32768+4*output.eval.data.next+semantic.eval.world.keys.length+1≤65528)
    (worldIdentity : world=semantic.eval.world)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ result : SectorLisp.X86.TokenScanResult,
      SectorLisp.X86.scanToken (AssemblyConcrete.readerInput semantic).pending [] semantic.eval.world.keys=some result ∧
    let afterWorld := {world with keys:=result.remaining,teletype:=world.teletype++fullImageSourceScanRequests semantic.eval.world.keys result.consumed}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=result.cache.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (fullImageSourceScanEvents semantic.eval.world.keys result.consumed) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*semantic.eval.data.next) result.token ∧
      final.bus.machine.arch.ip=185 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧ final.bus.machine.arch.regs .bp=result.cache.word ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      0<result.token.length ∧ semantic.eval.world.keys[result.consumed-1]?=some result.cache ∧
      1≤result.consumed ∧ result.consumed≤semantic.eval.world.keys.length ∧ result.remaining=semantic.eval.world.keys.drop result.consumed := by
  obtain ⟨scan,observed⟩ := fullImage_read_source_first_scan_exists source kind
  exact ⟨scan,observed,fullCompile_apply_read_source_finite_token_return auxiliary world profiles haltProfile waitProfile
    compiled pre keyboard stub data source kind functionWord argumentWord entry nativeReserve bufferRoom worldIdentity observed platform quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_source_first_scan_exists
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_first_scan_return
