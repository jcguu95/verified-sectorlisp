import SlispCompiler.Correctness.FullImageReadContinuationPatchLoaded
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
/- Actual mutable240 E9 into native6, consuming the real fresh queue left
   by odd239 POP DI. No DataBytesLoaded or DX role.
   Aided by Muse Spark and Codex. -/
private theorem cons_patch_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have same : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r;by_cases h : r=reg
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h]
  unfold SectorLisp.X86.setReg;rw [same]
theorem fullCompile_cons_live_patch_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=240) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (final : InputControl.State Memory) (event : RunControl.Event),
      lookupLabel image.labels 6=.ok target ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset:=240) (length:=6) (label:=6) built (by simp)
  have pointwise : ∀ {bytes : Array Nat} {index : Nat}, Full.buildRuntime image.labels=.ok bytes → index<3 →
      bytes[240+index]?=(resolvedRuntimePatchBytes 240 3 target)[index]? := by
    intro bytes index built inside
    rw [buildRuntime_consPatch_getElem? found built (by omega)]
    have choices : index=0 ∨ index=1 ∨ index=2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  have loaded := fullCompile_runtime_patch_relative_loaded compiled pre.runtimeWrites (by decide : 240+3≤471) found pointwise
  have preView : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit reserve := by
    rw [cons_patch_setReg_self];exact pre
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,cpu,core,arch,regs,memory,segments,flags,_resources,words,resumed⟩ :=
    fullImage_native_jump_cache_view_events false profiles haltProfile waitProfile preView loaded pre.codeSegment fixed (by decide)
      entry quiet.queue (by simpa [entry] using quiet.cursor) (by simp) platform quiet.toNativeReady
  have common := pre.readonly_register_frame memory segments (congrFun regs .cx) (congrFun regs .bp)
    (congrFun regs .sp) (congrFun regs .bx) (congrArg (fun flags=>flags.direction) flags)
  exact ⟨target,final,event,found,run,cpu,core,.cpu cpu (.zero _ world),arch,by rw [arch];rfl,
    regs,memory,segments,flags,common,keyboard.memory_frame memory,words,resumed⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_cons_live_patch_source_events
