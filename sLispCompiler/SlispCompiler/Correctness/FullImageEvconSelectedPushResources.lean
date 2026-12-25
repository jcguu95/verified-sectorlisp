import SlispCompiler.Correctness.FullImageEvconSelectedPushEvents
import SlispCompiler.Correctness.FullImagePairlisPushResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_evcon_selected_push_memory (st : State) :
    (fullImageEvconSelectedPushArch st).memory =
      (storeWord st .ss (st.regs .sp-2) (fullImageEvconSelectedPushValue st)).memory := by
  simp [fullImageEvconSelectedPushArch,fullImageEvconSelectedPushInstruction,FullCore.execute,SectorLisp.X86.execute,
    fullImageEvconSelectedPushValue,fullImageEvconSelectedPushAddress,fullImageEvconSelectedPushEA,
    SectorLisp.Intel8086.operandAddress,SectorLisp.Intel8086.effectiveOffset,SectorLisp.Intel8086.EA16.defaultSegment,SectorLisp.X86.readOperand,SectorLisp.X86.effectiveOffset,
    loadWord,setReg,setIp,storeWord,setMemory]

theorem fullImage_evcon_selected_push_resources_frame (st : State) :
    (fullImageEvconSelectedPushArch st).regs .sp = st.regs .sp-2 ∧
    (fullImageEvconSelectedPushArch st).regs .dx = st.regs .dx ∧
    (fullImageEvconSelectedPushArch st).regs .si = st.regs .si ∧
    (fullImageEvconSelectedPushArch st).regs .cx = st.regs .cx ∧
    (fullImageEvconSelectedPushArch st).regs .bx = st.regs .bx ∧
    (fullImageEvconSelectedPushArch st).regs .bp = st.regs .bp ∧
    (fullImageEvconSelectedPushArch st).segments = st.segments ∧
    (fullImageEvconSelectedPushArch st).flags = st.flags ∧
    (fullImageEvconSelectedPushArch st).memory = (storeWord st .ss (st.regs .sp-2) (fullImageEvconSelectedPushValue st)).memory :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fullImage_evcon_selected_push_memory st⟩

/-- The exact two real stack bytes are charged to the common reserve. -/
theorem fullImage_evcon_selected_push_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 2+childReserve ≤ reserve) :
    FullImageCallPre image semantic (fullImageEvconSelectedPushArch st) limit childReserve environment := by
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory⟩ := fullImage_evcon_selected_push_resources_frame st
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) (fullImageEvconSelectedPushValue st)
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : (fullImageEvconSelectedPushArch st).memory = stored.memory := memory
  have sameSegments : (fullImageEvconSelectedPushArch st).segments = stored.segments := segments
  have heap : MachineHeap (fullImageEvconSelectedPushArch st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageEvconSelectedPushArch st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageEvconSelectedPushArch st) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic (fullImageEvconSelectedPushArch st) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := fullImageEvconSelectedPushValue st)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := fullImageEvconSelectedPushValue st)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := fullImageEvconSelectedPushValue st)
  have native : CodeBytesLoaded image (fullImageEvconSelectedPushArch st) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image (fullImageEvconSelectedPushArch st) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageEvconSelectedPushArch st) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx


theorem fullImage_evcon_selected_push_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (fullImageEvconSelectedPushArch st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 lower
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,show (2 : Word) = BitVec.ofNat 16 2 by rfl,offset]
  rw [fullImage_evcon_selected_push_memory]
  change (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (fullImageEvconSelectedPushValue st)) address=st.memory address
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point];omega) (by rw [point];omega) (by rw [point];omega) outside

theorem fullImage_evcon_selected_push_caller_word {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (fullImageEvconSelectedPushArch st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have first := fullImage_evcon_selected_push_byte_frame ss lower upper
    (address := physical (st.segments .ss) offset) (Or.inr (by rw [point];omega))
  have second := fullImage_evcon_selected_push_byte_frame ss lower upper
    (address := physical (st.segments .ss) offset+1) (Or.inr (by rw [next];omega))
  unfold loadWord read16
  change read16 (fullImageEvconSelectedPushArch st).memory (physical (st.segments .ss) offset)=read16 st.memory (physical (st.segments .ss) offset)
  unfold read16
  rw [first,second]

theorem fullImage_evcon_selected_push_saved (st : State) :
    loadWord (fullImageEvconSelectedPushArch st) .ss ((fullImageEvconSelectedPushArch st).regs .sp)=fullImageEvconSelectedPushValue st := by
  unfold loadWord
  rw [show (fullImageEvconSelectedPushArch st).segments=st.segments from rfl,
    show (fullImageEvconSelectedPushArch st).regs .sp=st.regs .sp-2 from rfl,
    fullImage_evcon_selected_push_memory]
  exact write16_at _ _ _

end SlispCompiler.Correctness
