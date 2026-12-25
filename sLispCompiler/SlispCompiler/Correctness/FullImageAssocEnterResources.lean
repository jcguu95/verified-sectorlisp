import SlispCompiler.Correctness.FullImageAssocEnterEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual MOV374 preserves the complete common call representation. -/
theorem fullImage_assoc_enter_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImageAssocEnterArch st) limit reserve environment := by
  have frame : (fullImageAssocEnterArch st).memory = st.memory ∧
      (fullImageAssocEnterArch st).segments = st.segments ∧
      (fullImageAssocEnterArch st).regs .cx = st.regs .cx ∧
      (fullImageAssocEnterArch st).regs .bp = st.regs .bp ∧
      (fullImageAssocEnterArch st).regs .sp = st.regs .sp ∧
      (fullImageAssocEnterArch st).regs .bx = st.regs .bx ∧
      (fullImageAssocEnterArch st).regs .dx = st.regs .dx ∧
      (fullImageAssocEnterArch st).flags = st.flags := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨memory,segments,cx,bp,sp,bx,dx,flags⟩ := frame
  have heap : MachineHeap (fullImageAssocEnterArch st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageAssocEnterArch st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageAssocEnterArch st) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic (fullImageAssocEnterArch st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image (fullImageAssocEnterArch st) := by
    intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image (fullImageAssocEnterArch st) := by
    intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageAssocEnterArch st) := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx

/-- Every caller word survives; there are no RAM writes at MOV374. -/
theorem fullImage_assoc_enter_caller_word (st : State) (offset : Word) :
    loadWord (fullImageAssocEnterArch st) .ss offset = loadWord st .ss offset := by
  rfl

/-- Full source representation supplies the actual initial environment word at SI. -/
theorem fullCompile_assoc_enter_source_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : SectorLisp.Intel8086.InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : SectorLisp.Intel8086.InterruptLifecycle.Environment Memory}
    (profiles : SectorLisp.Intel8086.ExecutionData.Profiles)
    (haltProfile : SectorLisp.Intel8086.InputControl.HaltTrapProfile) (waitProfile : SectorLisp.Intel8086.InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=374)
    (platform : environment.platform=SectorLisp.Intel8086.OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      SectorLisp.Intel8086.RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip=376 ∧ final.bus.machine.arch.regs .si=encodePtr localEnvironment ∧
      (∀ reg,reg≠Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,loadWord final.bus.machine.arch .ss offset=loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨run,core⟩ := fullCompile_assoc_enter_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  refine ⟨fullImageAssocEnterReturned profiles before,_,run,core,?_,pre.environmentWord,?_,
    fullImage_assoc_enter_resources pre,data,fullImage_assoc_enter_caller_word _,fullImage_assoc_enter_quiet profiles before entry quiet⟩
  · change before.bus.machine.arch.ip+2=(376 : Word)
    rw [entry];rfl
  · intro reg distinct
    change (if reg=Reg.si then before.bus.machine.arch.regs .dx else before.bus.machine.arch.regs reg)=_
    rw [if_neg distinct]

end SlispCompiler.Correctness
