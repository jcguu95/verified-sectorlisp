import SlispCompiler.Correctness.FullImageReaderConsTailSteps
import SlispCompiler.Correctness.FullImageReaderConsTerminalResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Genuine allocation7 with terminal caller boundary32768, whole updated source state and reader ABI.
   Aided by Muse Spark and Codex. -/
/-- From real native6+24, all allocation/decoder/return actions are derived.
DX remains reader pending, BIOS world/cursor remain unchanged, and the same
returned state represents the whole runtimeAlloc heap and namespace. -/
theorem fullCompile_reader_cons_terminal_source_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {target limit reserve : Nat}
    {world : BiosWorld} {cursor : Word} {head tail : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (capacity : semantic.eval.data.next+1<8192)
    (car : before.regs .di=encodePtr head) (cdr : before.regs .ax=encodePtr tail)
    (headBound : PtrInHeap semantic.eval.data.next head) (tailBound : PtrInHeap semantic.eval.data.next tail)
    (found : lookupLabel image.labels 6=.ok target) (entry : before.ip=BitVec.ofNat 16 (target+24)) :
    SectorLisp.X86.BiosExecution 7 before (cons6 before) world world [] ∧
      FullImageReturnedExecutionPre image (runtimeAlloc semantic head tail) (cons6 before) limit (reserve+2) ∧
      FullImageKeyboardEnvironment (cons6 before) world cursor ∧
      (cons6 before).ip=loadWord before .ss (before.regs .sp) ∧
      (cons6 before).regs .ax=encodePtr (.cell semantic.eval.data.next) ∧
      (cons6 before).regs .di=encodePtr tail ∧ (cons6 before).regs .sp=before.regs .sp+2 ∧
      (cons6 before).regs .dx=before.regs .dx ∧ (cons6 before).regs .bp=before.regs .bp ∧
      (cons6 before).segments=before.segments ∧ (cons6 before).flags=before.flags ∧
      (∀ offset : Word,offset.toNat+1<32768 → loadWord (cons6 before) .ss offset=loadWord before .ss offset) := by
  have heap := pre.representation.runtime.evaluation.heap
  have ds : before.segments .ds=0x7c0 := heap.ds
  have ss : before.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have bx : before.regs .bx=2 := pre.bx
  have run := fullCompile_reader_cons_seven_steps (world := world) compiled pre.nativeCode pre.runtimeWrites pre.codeSegment ds found entry
  obtain ⟨runtime,native⟩ := fullImage_reader_cons_code compiled ds pre.runtimeWrites pre.nativeCode
  have segments : (cons6 before).segments=before.segments := by rfl
  have flags : (cons6 before).flags=before.flags := cons_flags before
  have outPre := fullImage_reader_cons_terminal_resources (out := cons6 before) compiled pre capacity car cdr
    headBound tailBound rfl rfl segments (congrArg Flags.direction flags) runtime native
  have queue := keyboard.reader_cons heap bx capacity
  have words (offset : Word) (bounded : offset.toNat+1<32768) :
      loadWord (cons6 before) .ss offset=loadWord before .ss offset := by
    have actual := fullImageCons_lower_word heap bx capacity bounded
    simpa only [loadWord,segments,ds,ss] using actual
  have ip : (cons6 before).ip=loadWord before .ss (before.regs .sp) := by
    change loadWord (cons5 before) .ss ((cons5 before).regs .sp)=_
    rw [cons5_regs]
    change loadWord (cons6 before) .ss (before.regs .sp)=_
    exact words _ pre.room.upper
  exact ⟨run,outPre,queue,ip,(cons6_regs before .ax).trans heap.frontier,
    (cons6_regs before .di).trans cdr,cons6_regs before .sp,cons6_regs before .dx,
    cons6_regs before .bp,segments,flags,words⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_terminal_source_return
