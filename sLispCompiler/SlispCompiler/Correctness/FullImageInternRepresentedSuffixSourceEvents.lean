import SlispCompiler.Correctness.FullImageInternFiniteScanReturnSourceEvents
import SectorLisp.X86.InternScanSuffix
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- A finite nonzero suffix and its NUL give an actual source execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_represented_suffix_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {target scratch limit reserve offset current : Nat} {name : List Byte} {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 30=.ok target)
    (platform : environment.platform=OperandBus.ramPlatform)
    (before : InputControl.State Memory)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+29))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if target%2=0 then [0xae] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29+(if target%2=0 then 1 else 0)))
    (accumulator : before.bus.machine.arch.regs .ax=0)
    (ready : FullImageNativeEventReady before before)
    (represented : SectorLisp.X86.SymbolName before.bus.machine.arch offset name)
    (inside : current≤name.length)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (offset+current))
    (segment : before.bus.machine.arch.segments .es=before.bus.machine.arch.segments .ds) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (3*(name.length-current+1)+1) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (3*(name.length-current+1)+1) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (3*(name.length-current+1)+1) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (offset+name.length+1) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have bytes := SectorLisp.X86.symbol_name_nul_scan_suffix represented inside destination segment
  obtain ⟨final,events,run,cpu,core,bios,ip,di,regs,memory,segments,resources,tokenPost,words,quiet,keyboardPost⟩ :=
    fullCompile_intern_finite_scan_return_source_events world profiles haltProfile waitProfile compiled found platform (name.length-current)
      before pre keyboard entry tokenRep queue cursor accumulator ready bytes.body bytes.terminal
  have finalDi : final.bus.machine.arch.regs .di=BitVec.ofNat 16 (offset+name.length+1) := by
    rw [di,destination,BitVec.ofNat_add_ofNat]
    congr 1;omega
  exact ⟨final,events,run,cpu,core,bios,ip,finalDi,regs,memory,segments,resources,tokenPost,words,quiet,keyboardPost⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_represented_suffix_source_events
