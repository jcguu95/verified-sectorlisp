import SlispCompiler.Correctness.FullImageTerminalStackRoom
import SlispCompiler.Correctness.FullImageReturnResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Complete call-state frame at the top-level return, permitting SP=32768.
   Aided by Muse Spark and Codex. -/
structure FullImageTerminalCallPost (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  room : FullImageTerminalStackRoom semantic machine limit reserve
  nativeCode : CodeBytesLoaded image machine
  runtimeWrites : RuntimePatchesLoaded image machine
  patchedRuntime : PatchedRuntimeCodeLoaded image machine
  codeSegment : machine.segments .cs=BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds=BitVec.ofNat 16 image.layout.segment
  stackSegment : machine.segments .ss=BitVec.ofNat 16 image.layout.segment
  extraSegment : machine.segments .es=BitVec.ofNat 16 image.layout.segment
  bx : machine.regs .bx=BitVec.ofNat 16 2
  direction : machine.flags.direction=false
  environmentWord : machine.regs .dx=encodePtr environment
  environmentBound : PtrInHeap semantic.eval.data.next environment

theorem FullImageCallPre.to_terminal {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic machine limit reserve environment) :
    FullImageTerminalCallPost image semantic machine limit reserve environment :=
  ⟨pre.representation,RuntimeStackRoom.to_terminal pre.room,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,
    pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,
    pre.direction,pre.environmentWord,pre.environmentBound⟩

theorem FullImageCallPre.return_terminal_control {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (memoryEq : final.memory=before.memory) (segmentsEq : final.segments=before.segments)
    (registersEq : final.regs=(setReg before .sp (before.regs .sp+2)).regs)
    (directionEq : final.flags.direction=before.flags.direction) :
    FullImageTerminalCallPost image semantic final limit reserve environment := by
  have cx : final.regs .cx=before.regs .cx := by rw [registersEq];rfl
  have bp : final.regs .bp=before.regs .bp := by rw [registersEq];rfl
  have bx : final.regs .bx=before.regs .bx := by rw [registersEq];rfl
  have dx : final.regs .dx=before.regs .dx := by rw [registersEq];rfl
  have heap : MachineHeap final semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segmentsEq .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memoryEq,segmentsEq] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields final semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memoryEq,segmentsEq] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval final :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memoryEq segmentsEq
  have stack : final.regs .sp=before.regs .sp+2 := by rw [registersEq];rfl
  have room := FullImageTerminalStackRoom.return_control pre.room stack
  have native : CodeBytesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image final := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memoryEq];exact loaded i inside⟩
  exact ⟨representation,room,native,runtime,patched,
    (congrFun segmentsEq .cs).trans pre.codeSegment,
    (congrFun segmentsEq .ds).trans pre.dataSegment,
    (congrFun segmentsEq .ss).trans pre.stackSegment,
    (congrFun segmentsEq .es).trans pre.extraSegment,bx.trans pre.bx,
    directionEq.trans pre.direction,dx.trans pre.environmentWord,pre.environmentBound⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageCallPre.to_terminal
#print axioms SlispCompiler.Correctness.FullImageCallPre.return_terminal_control
