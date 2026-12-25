import SlispCompiler.Correctness.FullImageAssocCompare3Events
import SlispCompiler.Correctness.FullImageAssocBranchFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Four actual Assoc instructions choose the source hit/miss route and
retain the natural queue for the next execution; all resources refer to the
SAME source/event/Core endpoint. No successful future lookup is a premise. -/
theorem fullCompile_assoc_iteration4_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key currentEnvironment binding tail other value : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=376)
    (environmentCell : Lisp.fetch semantic.eval.data.heap currentEnvironment=some (binding,tail))
    (bindingCell : Lisp.fetch semantic.eval.data.heap binding=some (other,value))
    (keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next key)
    (keyWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key)
    (environmentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr currentEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.assoc4 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if key=other then 383 else 376) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr binding+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (if key=other then FullImagePairlisQueuedQuiet before final 0x3c 383 384 else FullImageGcRecursiveEventQuiet before final) := by
  obtain ⟨middle,headEvents,headRun,headCore,headArch,ax,si,di,zf,common,loaded,words,headQuiet⟩ :=
    fullCompile_assoc_compare3_events profiles haltProfile waitProfile compiled pre data entry environmentCell bindingCell keyBound keyWord environmentWord platform quiet
  have fresh : FullImagePairlisQueuedQuiet middle middle 0x75 381 382 := {headQuiet with inputs:=rfl}
  obtain ⟨final,event,tailRun,tailCore,tailArch,finalCommon,finalData,queue,finalWords,tailReady⟩ :=
    fullCompile_assoc_branch_execution profiles haltProfile waitProfile compiled common loaded platform fresh
  have arch : final.bus.machine.arch=SectorLisp.X86.assoc4 before.bus.machine.arch := by
    rw [tailArch,fullImage_assoc_branch_arch,headArch];rfl
  have flags : final.bus.machine.arch.flags=middle.bus.machine.arch.flags := by rw [tailArch];rfl
  have regs : final.bus.machine.arch.regs=middle.bus.machine.arch.regs := by rw [tailArch];rfl
  have ready := headQuiet.toNativeReady.trans tailReady
  have sourceZero : (SectorLisp.X86.assoc3 before.bus.machine.arch).flags.zero=true ↔ key=other := by rw [←headArch];exact zf
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (if key=other then 383 else 376) := by
    rw [arch,SectorLisp.X86.assoc_loop_ip entry]
    by_cases same : key=other
    · rw [sourceZero.mpr same];simp [same]
    · have zero : (SectorLisp.X86.assoc3 before.bus.machine.arch).flags.zero=false := by
        cases flag : (SectorLisp.X86.assoc3 before.bus.machine.arch).flags.zero
        · rfl
        · exact False.elim (same (sourceZero.mp flag))
      rw [zero];simp [same]
  have boundary : if key=other then FullImagePairlisQueuedQuiet before final 0x3c 383 384 else FullImageGcRecursiveEventQuiet before final := by
    by_cases same : key=other
    · rw [if_pos same]
      have zero := zf.mpr same
      have q : final.bus.machine.prefetch.bytes=[0x3c] := by rw [queue,zero];rfl
      have next : final.bus.machine.prefetch.nextOffset=384 := by rw [queue,zero];rfl
      exact ready.queued q next (by simpa [same] using ip)
    · rw [if_neg same]
      have zero : middle.bus.machine.arch.flags.zero=false := by
        cases flag : middle.bus.machine.arch.flags.zero
        · rfl
        · exact False.elim (same (zf.mp flag))
      have q : final.bus.machine.prefetch.bytes=[] := by rw [queue,zero];rfl
      have next : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by rw [queue,zero,tailArch];rfl
      exact ready.fresh q next
  exact ⟨final,_,RunControl.steps_trans headRun (.next tailRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans headCore (.succ tailCore (.zero _)),arch,ip,
    (congrFun regs .ax).trans ax,(congrFun regs .si).trans si,(congrFun regs .di).trans di,finalCommon,finalData,
    fun offset => (finalWords offset).trans (words offset),boundary⟩

end SlispCompiler.Correctness
