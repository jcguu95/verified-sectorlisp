import SlispCompiler.Correctness.FullImageTerminalCallPost
import SlispCompiler.Correctness.FullImageSourceReturnResources
import SlispCompiler.Correctness.FullImageGcPaddingCollectionFrameEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual GC restores six bytes and retains resources at the terminal stack boundary.
    The original execution SP+5 bound suffices for terminal SP≤32768. -/
theorem fullImage_gc_return_terminal_stack_room
    {semantic : AssemblyConcrete.RuntimeEvalState} {before final : SectorLisp.X86.State}
    {heap : Heap} {next limit reserve : Nat}
    (room : SectorLisp.X86.RuntimeStackRoom semantic before limit reserve)
    (stack : final.regs .sp=before.regs .sp+6)
    (upper : (before.regs .sp).toNat+5<32768) :
    FullImageTerminalStackRoom (AssemblyConcrete.runtimeCollect semantic heap next) final limit reserve := by
  have six : (6 : Word).toNat=6 := by decide
  have number : (final.regs .sp).toNat=(before.regs .sp).toNat+6 := by
    rw [stack]
    simp only [BitVec.toNat_add,six]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [number];have lower := room.lower;omega
  · rw [number];omega
  · rw [number];have spare := room.spare;omega
  · intro symbol car cdr found
    change semantic.eval.atomicFields symbol=some (car,cdr) at found
    have atomic := room.atomic symbol car cdr found
    rw [number];omega

/-- GC continuation, actual restored DX and bounded source heap provide the
same endpoint's common full-image contract. No original-CS runtime contract
or separate successful history is used. -/
theorem fullImage_gc_return_terminal_common
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : SectorLisp.X86.State} {heap : Heap} {next limit reserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageGcPaddingPre image semantic before limit reserve)
    (representation : SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic heap next) final limit)
    (native : CodeBytesLoaded image final) (runtime : RuntimePatchesLoaded image final)
    (patched : PatchedRuntimeCodeLoaded image final)
    (continuation : FullImageGcCallerContinuationFrame before final)
    (stack : final.regs .sp=before.regs .sp+6) (upper : (before.regs .sp).toNat+5<32768)
    (environmentWord : final.regs .dx=SectorLisp.X86.encodePtr localEnvironment)
    (environmentBound : SectorLisp.X86.PtrInHeap next localEnvironment) :
    FullImageTerminalCallPost image (AssemblyConcrete.runtimeCollect semantic heap next) final limit reserve localEnvironment :=
  ⟨representation,fullImage_gc_return_terminal_stack_room pre.room stack upper,native,runtime,patched,
    (congrFun continuation.segments .cs).trans pre.codeSegment,
    (congrFun continuation.segments .ds).trans pre.dataSegment,
    (congrFun continuation.segments .ss).trans pre.stackSegment,
    (congrFun continuation.segments .es).trans pre.extraSegment,
    continuation.bx.trans pre.bx,continuation.direction.trans pre.direction,environmentWord,environmentBound⟩

theorem FullImageCallPre.source_eval_terminal_return
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : SectorLisp.X86.State}
    {limit reserve childReserve : Nat} {expression localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Eval reader printer input expression localEnvironment output result observations)
    (returned : FullImageTerminalCallPost image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp+2) :
    FullImageTerminalCallPost image output final limit reserve localEnvironment := by
  have room := FullImageTerminalStackRoom.return_control pre.room stack
  have fields := AssemblyConcrete.eval_atomic_fields source
  refine {returned with room:=⟨room.lower,room.upper,room.spare,?_⟩}
  intro symbol car cdr found
  rw [fields] at found
  exact room.atomic symbol car cdr found

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_gc_return_terminal_stack_room
#print axioms SlispCompiler.Correctness.fullImage_gc_return_terminal_common
#print axioms SlispCompiler.Correctness.FullImageCallPre.source_eval_terminal_return
