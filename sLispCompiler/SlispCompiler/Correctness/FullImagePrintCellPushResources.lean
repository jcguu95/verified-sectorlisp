import SlispCompiler.Correctness.FullImagePrintCellPushEvents
import SlispCompiler.Correctness.FullImagePairlisPushResources

/- Actual printer cell PUSH124; aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_print_cell_push_memory (st : State) :
    (fullImagePrintCellPushArch st).memory =
      (storeWord st .ss (st.regs .sp-2) (fullImagePrintCellPushValue st)).memory := by
  simp [fullImagePrintCellPushArch,fullImagePrintCellPushInstruction,FullCore.execute,SectorLisp.X86.execute,
    fullImagePrintCellPushValue,fullImagePrintCellPushAddress,fullImagePrintCellPushEA,
    SectorLisp.Intel8086.operandAddress,SectorLisp.Intel8086.effectiveOffset,SectorLisp.Intel8086.EA16.defaultSegment,SectorLisp.X86.readOperand,SectorLisp.X86.effectiveOffset,
    loadWord,setReg,setIp,storeWord,setMemory]

theorem fullImage_print_cell_push_resources_frame (st : State) :
    (fullImagePrintCellPushArch st).regs .sp = st.regs .sp-2 ∧
    (fullImagePrintCellPushArch st).regs .dx = st.regs .dx ∧
    (fullImagePrintCellPushArch st).regs .si = st.regs .si ∧
    (fullImagePrintCellPushArch st).regs .cx = st.regs .cx ∧
    (fullImagePrintCellPushArch st).regs .bx = st.regs .bx ∧
    (fullImagePrintCellPushArch st).regs .bp = st.regs .bp ∧
    (fullImagePrintCellPushArch st).segments = st.segments ∧
    (fullImagePrintCellPushArch st).flags = st.flags ∧
    (fullImagePrintCellPushArch st).memory = (storeWord st .ss (st.regs .sp-2) (fullImagePrintCellPushValue st)).memory :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fullImage_print_cell_push_memory st⟩

/-- The exact two real stack bytes are charged to the common reserve. -/
theorem fullImage_print_cell_push_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 2+childReserve ≤ reserve) :
    FullImageCallPre image semantic (fullImagePrintCellPushArch st) limit childReserve environment := by
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory⟩ := fullImage_print_cell_push_resources_frame st
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) (fullImagePrintCellPushValue st)
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : (fullImagePrintCellPushArch st).memory = stored.memory := memory
  have sameSegments : (fullImagePrintCellPushArch st).segments = stored.segments := segments
  have heap : MachineHeap (fullImagePrintCellPushArch st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImagePrintCellPushArch st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImagePrintCellPushArch st) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic (fullImagePrintCellPushArch st) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := fullImagePrintCellPushValue st)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := fullImagePrintCellPushValue st)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := fullImagePrintCellPushValue st)
  have native : CodeBytesLoaded image (fullImagePrintCellPushArch st) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image (fullImagePrintCellPushArch st) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImagePrintCellPushArch st) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx


theorem fullImage_print_cell_push_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (fullImagePrintCellPushArch st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 lower
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,show (2 : Word) = BitVec.ofNat 16 2 by rfl,offset]
  rw [fullImage_print_cell_push_memory]
  change (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (fullImagePrintCellPushValue st)) address=st.memory address
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point];omega) (by rw [point];omega) (by rw [point];omega) outside

theorem fullImage_print_cell_push_caller_word {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (fullImagePrintCellPushArch st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have first := fullImage_print_cell_push_byte_frame ss lower upper
    (address := physical (st.segments .ss) offset) (Or.inr (by rw [point];omega))
  have second := fullImage_print_cell_push_byte_frame ss lower upper
    (address := physical (st.segments .ss) offset+1) (Or.inr (by rw [next];omega))
  unfold loadWord read16
  change read16 (fullImagePrintCellPushArch st).memory (physical (st.segments .ss) offset)=read16 st.memory (physical (st.segments .ss) offset)
  unfold read16
  rw [first,second]

theorem fullImage_print_cell_push_saved (st : State) :
    loadWord (fullImagePrintCellPushArch st) .ss ((fullImagePrintCellPushArch st).regs .sp)=fullImagePrintCellPushValue st := by
  unfold loadWord
  rw [show (fullImagePrintCellPushArch st).segments=st.segments from rfl,
    show (fullImagePrintCellPushArch st).regs .sp=st.regs .sp-2 from rfl,
    fullImage_print_cell_push_memory]
  exact write16_at _ _ _

end SlispCompiler.Correctness
