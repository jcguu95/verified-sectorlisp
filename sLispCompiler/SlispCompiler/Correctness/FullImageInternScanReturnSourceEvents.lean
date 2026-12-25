import SlispCompiler.Correctness.FullImageInternJumpSearchResources
import SlispCompiler.Correctness.FullImageInternSkipBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The final actual E9 resumes the next candidate at native30.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_scan_return_jump_loaded {text : String} {image : Image} {st : SectorLisp.X86.State} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 30=.ok target) :
    target+41≤65536 ∧ NativeGcRelativeJumpLoaded image st (target+38) target := by
  obtain ⟨actual,actualFound,_,base,_,_,window⟩ := fullCompile_nativeInternSkipCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+38-image.layout.codeStart=target-image.layout.codeStart+38 := by omega
  have literal : NativeSourceLiteralLoaded image st (target+38) ([0xe9]++relativeBytes target (target+41)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using window) code
  have length := congrArg List.length window
  simp [relativeBytes,wordBytes] at length
  have bound : target+41≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨bound,by simpa only [NativeGcRelativeJumpLoaded,NativeSourceLiteralLoaded,Nat.add_assoc,show 38+3=41 by rfl] using literal⟩
theorem fullCompile_intern_scan_return_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+38))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+38))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ FullImageNativeJumpFrame before final ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨bound,loaded⟩ := fullCompile_intern_scan_return_jump_loaded compiled pre.projection.nativeCode found
  obtain ⟨final,events,run,cpu,core,bios,ip,frame,resources,tokenPost,quiet,keyboardPost⟩ :=
    fullImage_intern_jump_search_resources false world profiles haltProfile waitProfile compiled pre keyboard tokenRep loaded
      bound entry (by simpa using queue) (by simpa using cursor) (by simp) platform ready
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments]
  exact ⟨final,events,run,cpu,core,bios,ip,frame,resources,tokenPost,words,quiet,keyboardPost⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_scan_return_jump_loaded
#print axioms SlispCompiler.Correctness.fullCompile_intern_scan_return_source_events
