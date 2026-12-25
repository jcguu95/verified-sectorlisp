import SlispCompiler.Correctness.FullImageInternCompareDispatchSourceEvents
import SectorLisp.X86.SymbolScanRep
import SectorLisp.X86.InternCandidateCompareResources
import SlispCompiler.Correctness.FullImageInternCandidateDispatchSourceEvents
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageInternSearchResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual candidate count/candidate moves retain the saved-frontier resource
contract and the natural prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_candidate_record_dispatch_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {start finish candidate : Nat} {records : List (Nat × List Byte)}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+6))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x38]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if target%2=0 then 0 else 1)))
    (scan : SectorLisp.X86.SymbolScanRep before.bus.machine.arch start records finish)
    (valid : candidate=finish ∨ ∃ name,(candidate,name) ∈ records)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (compared branched final : InputControl.State Memory) (compareEvent branchEvent : RunControl.Event) (jumpEvents : List RunControl.Event),
      lookupLabel image.labels 32=.ok next ∧
      branched=fullImageNativeBranchReturned .equal (decide (target%2≠0)) profiles (target+8) compared ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        ([compareEvent]++([branchEvent]++jumpEvents)) (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if candidate=finish then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+16)) ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch start records finish ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=compared.bus.machine.arch.flags ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨next,compared,branched,final,compareEvent,branchEvent,jumpEvents,nextFound,branchState,run,cpu,core,bios,ip,regs,memory,
    segments,flags,resources,tokenPost,words,quiet,finalKeyboard⟩ :=
    fullCompile_intern_compare_dispatch_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  have nul : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di))=0 ↔ candidate=finish := by
    rw [destination]
    rcases valid with terminal | ⟨name,member⟩
    · rw [terminal]
      exact ⟨fun _ => rfl,fun _ => scan.terminal⟩
    · have represented := scan.names candidate name member
      have nonzero := SectorLisp.X86.intern_symbol_first_byte_nonzero represented.1 represented.2
      have bound := (SectorLisp.X86.symbol_scan_record_bounds scan.chain member).2
      constructor
      · intro zero;exact False.elim (nonzero zero)
      · intro equal;omega
  have sourceIp : final.bus.machine.arch.ip=(if candidate=finish then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+16)) := by
    simpa only [nul] using ip
  have finalScan : SectorLisp.X86.SymbolScanRep final.bus.machine.arch start records finish :=
    SectorLisp.X86.symbol_scan_frame scan (by intro offset inside;rw [memory,segments])
  exact ⟨next,compared,branched,final,compareEvent,branchEvent,jumpEvents,nextFound,branchState,run,cpu,core,bios,sourceIp,finalScan,
    regs,memory,segments,flags,resources,tokenPost,words,quiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_candidate_record_dispatch_source_events
