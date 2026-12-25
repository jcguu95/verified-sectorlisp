import SlispCompiler.Correctness.FullImageInternCopyCode
import SectorLisp.X86.InternCopyTable
import SectorLisp.X86.InternCopyRepresentation
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual copied ordered namespace and unchanged original evaluator.
   Aided by Muse Spark and Codex. -/
def nativeInternAppendedSemantic (semantic : RuntimeEvalState) (token : List Byte) : RuntimeEvalState :=
  {semantic with records := semantic.records++[(semantic.finish,token)],finish := semantic.finish+token.length+1}
theorem fullImage_intern_copy_resources {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before : State} {frontier : Word} {limit reserve scratch : Nat} {token : List Byte}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    (tokenRep : ScratchTokenRep before scratch token) (nonempty : token≠[])
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 semantic.finish)
    (count : before.regs .cx=BitVec.ofNat 16 (token.length+1))
    (order : semantic.finish≤scratch) (sourceEnd : scratch+token.length+1<65536)
    (within : semantic.finish+token.length+1≤limit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish) :
    FullImageInternSearchResources image (nativeInternAppendedSemantic semantic token) (internCopy before) frontier limit reserve ∧
      SymbolName (internCopy before) semantic.finish token := by
  let out := internCopy before
  let projected := setReg out .cx frontier
  have old := pre.projection.representation.runtime.evaluation
  have ds : before.segments .ds=0x7c0 := old.heap.ds
  have es : before.segments .es=0x7c0 := by
    change (setReg before .cx frontier).segments .es=0x7c0
    rw [pre.projection.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ss : before.segments .ss=0x7c0 := by
    change (setReg before .cx frontier).segments .ss=0x7c0
    rw [pre.projection.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have forward : before.flags.direction=false := pre.projection.direction
  have spare : ReaderSpareBytes before semantic.finish limit :=
    reader_spare_readonly_frame pre.projection.representation.spare rfl rfl
  have destinationEnd : semantic.finish+token.length+1<32768 := by have h:=spare.bounded;omega
  have frame := intern_copy_data_frame before
  have heap : MachineHeap projected semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun frame.2.1 .ds).trans old.heap.ds,old.heap.capacity,old.heap.frontier,
      old.heap.domain,old.heap.children,?_⟩
    intro address car cdr defined
    have bound : address<8192 := Nat.lt_trans (old.heap.domain address car cdr defined) old.heap.capacity
    have carFrame := intern_copy_heap_field source destination count forward ds es sourceEnd destinationEnd bound 0 (by decide)
    have cdrFrame := intern_copy_heap_field source destination count forward ds es sourceEnd destinationEnd bound 2 (by decide)
    have carWord : loadWord projected .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by simpa [projected,out,loadWord,setReg] using carFrame
    have cdrWord : loadWord projected .ds (encodeCell address+BitVec.ofNat 16 2)=loadWord before .ds (encodeCell address+BitVec.ofNat 16 2) := cdrFrame
    exact ⟨carWord.trans (old.heap.encoded address car cdr defined).1,cdrWord.trans (old.heap.encoded address car cdr defined).2⟩
  have atomic : AtomicFieldsRep semantic.eval.atomicFields projected semantic.eval.data.next := by
    apply atomic_fields_frame old.atomic old.heap.ds (congrFun frame.2.1 .ds)
    · have bytes := intern_copy_atomic_bytes source destination count forward ds es sourceEnd destinationEnd fields
      intro symbol car cdr defined distance field
      exact bytes symbol car cdr defined distance field
    · intro symbol car cdr defined;exact (old.atomic symbol car cdr defined).2.1
  have cache : projected.regs .bp=semantic.eval.cache :=
    (frame.1 .bp (by decide) (by decide) (by decide)).trans old.cache
  have evaluation : EvalMemoryRep semantic.eval projected := ⟨heap,atomic,cache⟩
  have scan : SymbolScanRep before 0 semantic.records semantic.finish :=
    symbol_scan_frame pre.projection.representation.runtime.symbols (by intro offset bound;rfl)
  have empty := spare.bytes (semantic.finish+token.length+1) (by omega) within
  have copiedScan := intern_copy_symbol_scan scan tokenRep nonempty source destination count forward ds es order sourceEnd destinationEnd empty
  have copiedSpare := intern_copy_spare_bytes spare within source destination count forward ds es sourceEnd
  have representation : RuntimeSpareRep (nativeInternAppendedSemantic semantic token) projected limit :=
    ⟨⟨evaluation,symbol_scan_frame copiedScan (by intro offset bound;rfl)⟩,
      reader_spare_readonly_frame copiedSpare rfl rfl⟩
  have stack : projected.regs .sp=before.regs .sp := frame.1 .sp (by decide) (by decide) (by decide)
  have room : RuntimeStackRoom (nativeInternAppendedSemantic semantic token) projected limit reserve := by
    constructor
    · rw [stack];exact pre.projection.room.lower
    · rw [stack];exact pre.projection.room.upper
    · rw [stack];exact pre.projection.room.spare
    · intro symbol car cdr defined;rw [stack];exact pre.projection.room.atomic symbol car cdr defined
  obtain ⟨native,runtime,patched⟩ := fullImage_intern_copy_code (before := before) compiled pre.projection.nativeCode
    pre.projection.runtimeWrites pre.projection.patchedRuntime source destination count forward ds es sourceEnd destinationEnd
  have projection : FullImageExecutionPre image (nativeInternAppendedSemantic semantic token) projected limit reserve :=
    ⟨representation,room,native,runtime,patched,
      (congrFun frame.2.1 .cs).trans pre.projection.codeSegment,
      (congrFun frame.2.1 .ds).trans pre.projection.dataSegment,
      (congrFun frame.2.1 .ss).trans pre.projection.stackSegment,
      (congrFun frame.2.1 .es).trans pre.projection.extraSegment,
      (frame.1 .bx (by decide) (by decide) (by decide)).trans pre.projection.bx,
      (congrArg Flags.direction frame.2.2).trans forward⟩
  have upper : (before.regs .sp).toNat+1<32768 := pre.projection.room.upper
  have floor : semantic.finish+token.length+1≤(before.regs .sp).toNat := by
    have h : limit+1≤(before.regs .sp).toNat-reserve := pre.projection.room.spare
    omega
  have saved : loadWord out .ss (out.regs .sp)=frontier := by
    rw [frame.1 .sp (by decide) (by decide) (by decide)]
    exact (intern_copy_stack_word source destination count forward ds es ss sourceEnd destinationEnd floor upper).trans pre.saved
  exact ⟨⟨projection,saved⟩,intern_copy_symbol_name tokenRep source destination count forward ds es order sourceEnd destinationEnd⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_copy_resources
