import SlispCompiler.Correctness.FullImageExecutionReturnResources

/- A real caller return may leave SP at32768, one past the protected stack.
Recursive entry requires a valid current caller word; terminal return does not
invent another caller word at the new SP. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

structure FullImageReturnedStackRoom (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State) (limit reserve : Nat) : Prop where
  lower : 512+reserve≤(machine.regs .sp).toNat
  upper : (machine.regs .sp).toNat≤32768
  spare : limit+1≤(machine.regs .sp).toNat-reserve
  atomic : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) →
    symbol+3<(machine.regs .sp).toNat-reserve

structure FullImageReturnedExecutionPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  room : FullImageReturnedStackRoom semantic machine limit reserve
  nativeCode : CodeBytesLoaded image machine
  runtimeWrites : RuntimePatchesLoaded image machine
  patchedRuntime : PatchedRuntimeCodeLoaded image machine
  codeSegment : machine.segments .cs = BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds = BitVec.ofNat 16 image.layout.segment
  stackSegment : machine.segments .ss = BitVec.ofNat 16 image.layout.segment
  extraSegment : machine.segments .es = BitVec.ofNat 16 image.layout.segment
  bx : machine.regs .bx = BitVec.ofNat 16 2
  direction : machine.flags.direction = false


theorem FullImageReturnedExecutionPre.toExecutionPre {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} (pre : FullImageReturnedExecutionPre image semantic machine limit reserve)
    (upper : (machine.regs .sp).toNat+1<32768) : FullImageExecutionPre image semantic machine limit reserve :=
  ⟨pre.representation,⟨pre.room.lower,upper,pre.room.spare,pre.room.atomic⟩,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,
    pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩

theorem fullImage_returned_stack_boundary_counterexample :
    32766+1<32768 ∧ ¬32766+3<32768 ∧ 32766+2=32768 := by decide

theorem FullImageExecutionPre.return_boundary_restore {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (memoryEq : final.memory = before.memory) (segmentsEq : final.segments = before.segments)
    (registersEq : final.regs=(SectorLisp.X86.setReg before .sp (before.regs .sp+2)).regs)
    (directionEq : final.flags.direction = before.flags.direction) :
    FullImageReturnedExecutionPre image semantic final limit (reserve+2) := by
  have upper := pre.room.upper
  have cx : final.regs .cx=before.regs .cx := by rw [registersEq];rfl
  have bp : final.regs .bp=before.regs .bp := by rw [registersEq];rfl
  have bx : final.regs .bx=before.regs .bx := by rw [registersEq];rfl
  have sp : (final.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [registersEq]
    change (before.regs .sp+2).toNat=(before.regs .sp).toNat+2
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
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
  have room : FullImageReturnedStackRoom semantic final limit (reserve+2) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have := pre.room.lower;omega
    · rw [sp];omega
    · rw [sp];have := pre.room.spare;omega
    · intro symbol car cdr found;rw [sp];have := pre.room.atomic symbol car cdr found;omega
  have native : CodeBytesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image final := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memoryEq];exact loaded i inside⟩
  exact ⟨representation,room,native,runtime,patched,
    (congrFun segmentsEq .cs).trans pre.codeSegment,(congrFun segmentsEq .ds).trans pre.dataSegment,
    (congrFun segmentsEq .ss).trans pre.stackSegment,(congrFun segmentsEq .es).trans pre.extraSegment,
    bx.trans pre.bx,directionEq.trans pre.direction⟩

end SlispCompiler.Correctness
