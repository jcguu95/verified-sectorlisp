import SlispCompiler.Correctness.FullImageEvalPatchEvents
import SlispCompiler.Correctness.FullImageNativeJumpResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual patched409 RAM bytes supply the generic relocated E9 contract,
independent of whether CALL delivered a fresh queue or an old opcode was queued. -/
theorem fullCompile_eval_patch_relative_loaded {text : String} {image : Image} {machine : ArchitecturalState} {target : Nat}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine)
    (found : lookupLabel image.labels 4=.ok target) : NativeGcRelativeJumpLoaded image machine 409 target := by
  intro i byte selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have member := runtimeCode_selectedPatch_member (offset:=409) (length:=6) (label:=4)
    (shape:=fullCompile_runtimeBuiltShape compiled) found inside (by omega : 409+i<471)
    (by intro runtime index built bounded;exact buildRuntime_evalPatch_getElem? found built (by omega))
  have actual := runtime (409+i) _ member
  have same : BitVec.ofNat 8 ((resolvedRuntimePatchBytes 409 6 target)[i]?.getD 0)=byte := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [resolvedRuntimePatchBytes,relativeBytes,wordBytes] at selected ⊢ <;>
      exact selected
  rw [same] at actual
  exact actual

/-- Fresh CALL409 executes the actual patched E9 in SAME event/Core, retaining
full source/caller resources at the real compiler native Eval label4. -/
theorem fullCompile_eval_patch_fresh_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=409)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 (image.entry+13)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  exact fullImage_native_jump_resources false profiles haltProfile waitProfile pre data
    (fullCompile_eval_patch_relative_loaded compiled pre.runtimeWrites (fullCompile_label4 compiled)) pre.codeSegment fixed (by decide)
    entry quiet.queue (quiet.cursor.trans entry) (by intro impossible;cases impossible) platform quiet.toNativeReady

end SlispCompiler.Correctness
