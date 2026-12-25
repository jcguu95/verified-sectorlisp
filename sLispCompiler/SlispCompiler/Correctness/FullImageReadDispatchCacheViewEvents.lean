import SlispCompiler.Correctness.FullImageReadDispatchJeCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Compose actual full-image CMP/JE at185/187. The branch target is derived
from the executed byte comparison, retaining the exact sampled prefetch.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read_dispatch_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=185)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (compared final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=2 ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      compared.bus.machine.arch=SectorLisp.X86.getObjectCompare before.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.getObjectDispatch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then 288 else 189) ∧
      SectorLisp.X86.GetObjectDispatchPost before.bus.machine.arch final.bus.machine.arch ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then
        {bytes:=[],nextOffset:=288} else (fullImageShortBranchConsumed true compared.bus.machine 187).prefetch) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,cmpEvent,cmpRun,cmpCpu,cmpCore,cmpBios,cmpArch,cmpIP,zero,cmpRegs,cmpMemory,cmpSegments,cmpPre,cmpToken,
    cmpWords,queue,cursor,cmpReady,cmpKeyboard⟩ :=
    fullCompile_read_dispatch_cmp_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard entry tokenRep platform quiet
  obtain ⟨final,jeEvent,jeRun,jeCpu,jeCore,jeBios,jeArch,jeIP,jeRegs,jeMemory,jeSegments,jeFlags,jePre,jeToken,jeWords,
    jePrefetch,jeReady,jeKeyboard⟩ :=
    fullCompile_read_dispatch_je_cache_view_events world profiles haltProfile waitProfile compiled cmpPre cmpKeyboard cmpIP cmpToken
      queue cursor platform {cmpReady with inputs:=rfl}
  have canonical : final.bus.machine.arch=SectorLisp.X86.getObjectDispatch before.bus.machine.arch := by rw [jeArch,cmpArch];rfl
  have ip : final.bus.machine.arch.ip=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then 288 else 189) := by
    by_cases opening : SectorLisp.X86.readByteReg before.bus.machine.arch .al=40
    · have z := zero.mpr opening;simpa only [opening,z,Bool.false_eq_true,↓reduceIte] using jeIP
    · have z : compared.bus.machine.arch.flags.zero=false := Bool.eq_false_iff.mpr (fun h => opening (zero.mp h))
      simpa only [opening,z,Bool.false_eq_true,↓reduceIte] using jeIP
  have actualPrefetch : final.bus.machine.prefetch=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then
      {bytes:=[],nextOffset:=288} else (fullImageShortBranchConsumed true compared.bus.machine 187).prefetch) := by
    by_cases opening : SectorLisp.X86.readByteReg before.bus.machine.arch .al=40
    · have z := zero.mpr opening;simpa only [opening,z,Bool.false_eq_true,↓reduceIte] using jePrefetch
    · have z : compared.bus.machine.arch.flags.zero=false := Bool.eq_false_iff.mpr (fun h => opening (zero.mp h))
      simpa only [opening,z,Bool.false_eq_true,↓reduceIte] using jePrefetch
  have post : SectorLisp.X86.GetObjectDispatchPost before.bus.machine.arch final.bus.machine.arch :=
    ⟨ip,jeMemory.trans cmpMemory,jeSegments.trans cmpSegments,jeRegs.trans cmpRegs,
      by rw [jeFlags,cmpArch];rfl,by rw [jeFlags,cmpArch];rfl,by rw [jeFlags,cmpArch];rfl⟩
  exact ⟨compared,final,[cmpEvent,jeEvent],.next cmpRun (.next jeRun (.refl _)),rfl,
    .succ cmpCore (.succ jeCore (.zero _)),SectorLisp.X86.bios_execution_append cmpBios jeBios,
    cmpArch,canonical,ip,post,jePre,jeToken,fun offset => (jeWords offset).trans (cmpWords offset),
    actualPrefetch,{jeReady with inputs:=jeReady.inputs.trans cmpReady.inputs},jeKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_dispatch_cache_view_events
