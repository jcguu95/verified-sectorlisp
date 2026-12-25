import SlispCompiler.Correctness.FullImageTeletypeScratchResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Pure echo frames and actual RET restore the source caller reserve.
Aided by Muse Spark and Codex. -/
private theorem fullImage_put_char_dispatch_frame (machine : State) :
    (putCharDispatch machine).memory=machine.memory ∧
    (putCharDispatch machine).segments=machine.segments ∧
    (putCharDispatch machine).regs=machine.regs := by
  have compareMemory : (putCharCompare machine).memory=machine.memory := by
    change (byteAluData _ .cmp .al _).memory=machine.memory
    rw [byteAlu_memory]
    rfl
  have compareSegments : (putCharCompare machine).segments=machine.segments := by
    change (byteAluData _ .cmp .al _).segments=machine.segments
    rw [byteAlu_segments]
    rfl
  have compareRegs : (putCharCompare machine).regs=machine.regs := by
    change (byteAluData _ .cmp .al _).regs=machine.regs
    rw [byte_cmp_registers]
    rfl
  by_cases taken : conditionHolds (putCharCompare machine).flags .equal=true
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]


private theorem echo_dispatch_direction (before : State) :
    (putCharDispatch before).flags.direction = before.flags.direction := by
  by_cases taken : conditionHolds (putCharCompare before).flags .equal = true
  · simp [putCharDispatch, SectorLisp.X86.execute, setIp, taken]; rfl
  · simp [putCharDispatch, SectorLisp.X86.execute, setIp, taken]; rfl

/-- Real RET restores two bytes of the original caller reserve. The upper
bound is derived from that caller, not from a fictional next stack word. -/
theorem FullImageExecutionPre.echo_return_control {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before out : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (memory : out.memory = before.memory) (segments : out.segments = before.segments)
    (cx : out.regs .cx = before.regs .cx) (bp : out.regs .bp = before.regs .bp)
    (bx : out.regs .bx = before.regs .bx) (stack : out.regs .sp = before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3 < 32768)
    (direction : out.flags.direction = before.flags.direction) :
    FullImageExecutionPre image semantic out limit (reserve+2) := by
  let fixed : State := {out with regs := fun (reg : Reg) => if reg = Reg.sp then before.regs Reg.sp else out.regs reg}
  have fixedMemory : fixed.memory = before.memory := memory
  have fixedSegments : fixed.segments = before.segments := segments
  have fixedCx : fixed.regs .cx = before.regs .cx := cx
  have fixedBp : fixed.regs .bp = before.regs .bp := bp
  have fixedBx : fixed.regs .bx = before.regs .bx := bx
  have fixedSp : fixed.regs .sp = before.regs .sp := rfl
  have fixedPre := pre.scratch_readonly compiled fixedMemory fixedSegments fixedCx fixedBp fixedSp fixedBx direction
  have old := fixedPre.representation.runtime.evaluation
  have heap : MachineHeap out semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨old.heap.ds, old.heap.capacity,
      cx.trans pre.representation.runtime.evaluation.heap.frontier, old.heap.domain, old.heap.children, ?_⟩
    intro a p q found
    exact old.heap.encoded a p q found
  have evaluation : EvalMemoryRep semantic.eval out := ⟨heap, old.atomic, bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep fixedPre.representation evaluation (by rfl) (by rfl)
  have sp : (out.regs .sp).toNat = (before.regs .sp).toNat+2 := by
    rw [stack]
    simp only [BitVec.toNat_add, show (2 : Word).toNat=2 by decide]
    omega
  have room : RuntimeStackRoom semantic out limit (reserve+2) := by
    constructor
    · rw [sp]; have lower := pre.room.lower; omega
    · rw [sp]; omega
    · rw [sp]; have floor := pre.room.spare; omega
    · intro symbol p q found
      rw [sp]; have floor := pre.room.atomic symbol p q found; omega
  have native : CodeBytesLoaded image out := by intro i byte member; rw [memory]; exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image out := by intro i byte member; rw [memory]; exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image out := by
    obtain ⟨bytes, members, loaded⟩ := pre.patchedRuntime
    exact ⟨bytes, members, by intro i bound; rw [memory]; exact loaded i bound⟩
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched segments bx direction

/-- MOV AH,0Eh changes AX while retaining all source resources. -/
theorem fullImage_echo_request_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (putCharRequestState before) limit reserve := by
  have frame := put_char_request_frame before
  exact pre.scratch_readonly compiled frame.2.2.1 frame.2.2.2.1
    (frame.2.2.2.2.2 .cx (by decide)) (frame.2.2.2.2.2 .bp (by decide))
    (frame.2.2.2.2.2 .sp (by decide)) (frame.2.2.2.2.2 .bx (by decide))
    (congrArg Flags.direction frame.2.2.2.2.1)

/-- Actual CMP/JE/XOR147 produces LF while keeping the complete entry. -/
theorem fullImage_echo_lf_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (auxiliary : Bool) :
    FullImageExecutionPre image semantic (putLfState auxiliary (putCharDispatch before)) limit reserve := by
  have dispatch := fullImage_put_char_dispatch_frame before
  have current := pre.scratch_readonly compiled dispatch.1 dispatch.2.1
    (congrFun dispatch.2.2 .cx) (congrFun dispatch.2.2 .bp) (congrFun dispatch.2.2 .sp)
    (congrFun dispatch.2.2 .bx) (echo_dispatch_direction before)
  have frame := put_lf_frame (putCharDispatch before) auxiliary
  exact current.scratch_readonly compiled frame.1 frame.2.1
    (frame.2.2.1 .cx (by decide)) (frame.2.2.1 .bp (by decide))
    (frame.2.2.1 .sp (by decide)) (frame.2.2.1 .bx (by decide)) frame.2.2.2.1

/-- Actual CMP/JE/XCHG/RET retains source resources and restores caller room.
It allows AX/DX and arithmetic flags to change as the machine requires. -/
theorem fullImage_echo_return_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (upper : (before.regs .sp).toNat+3 < 32768) :
    FullImageExecutionPre image semantic (putCharReturn before) limit (reserve+2) := by
  have dispatch := fullImage_put_char_dispatch_frame before
  have memory : (putCharReturn before).memory = before.memory := dispatch.1
  have segments : (putCharReturn before).segments = before.segments := dispatch.2.1
  have cx : (putCharReturn before).regs .cx = before.regs .cx := by
    change (putCharDispatch before).regs .cx = _; exact congrFun dispatch.2.2 .cx
  have bp : (putCharReturn before).regs .bp = before.regs .bp := by
    change (putCharDispatch before).regs .bp = _; exact congrFun dispatch.2.2 .bp
  have bx : (putCharReturn before).regs .bx = before.regs .bx := by
    change (putCharDispatch before).regs .bx = _; exact congrFun dispatch.2.2 .bx
  have sp : (putCharReturn before).regs .sp = before.regs .sp+2 := by
    change (putCharDispatch before).regs .sp+2 = _; rw [dispatch.2.2]
  exact pre.echo_return_control compiled memory segments cx bp bx sp upper (echo_dispatch_direction before)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.echo_return_control
#print axioms SlispCompiler.Correctness.fullImage_echo_request_common
#print axioms SlispCompiler.Correctness.fullImage_echo_lf_common
#print axioms SlispCompiler.Correctness.fullImage_echo_return_common
