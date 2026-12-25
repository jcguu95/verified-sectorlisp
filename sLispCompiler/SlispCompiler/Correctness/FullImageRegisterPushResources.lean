import SlispCompiler.Correctness.FullImagePairlisPushResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_register_push_resources_frame (register : Reg) (registerNe : register ≠ .sp) (st : State) :
    ((execute (.push (.reg register)) 1 st)).regs .sp = st.regs .sp-2 ∧
    ((execute (.push (.reg register)) 1 st)).regs .dx = st.regs .dx ∧
    ((execute (.push (.reg register)) 1 st)).regs .si = st.regs .si ∧
    ((execute (.push (.reg register)) 1 st)).regs .cx = st.regs .cx ∧
    ((execute (.push (.reg register)) 1 st)).regs .bx = st.regs .bx ∧
    ((execute (.push (.reg register)) 1 st)).regs .bp = st.regs .bp ∧
    ((execute (.push (.reg register)) 1 st)).segments = st.segments ∧
    ((execute (.push (.reg register)) 1 st)).flags = st.flags ∧
    ((execute (.push (.reg register)) 1 st)).memory = (storeWord st .ss (st.regs .sp-2) (st.regs register)).memory :=
  by cases register <;> simp_all [execute,readOperand,setReg,setIp,storeWord,setMemory]

/-- The exact two real stack bytes are charged to the common reserve. -/
theorem fullImage_register_push_resources (register : Reg) (registerNe : register ≠ .sp) {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 2+childReserve ≤ reserve) :
    FullImageCallPre image semantic ((execute (.push (.reg register)) 1 st)) limit childReserve environment := by
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory⟩ := fullImage_register_push_resources_frame register registerNe st
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) (st.regs register)
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : ((execute (.push (.reg register)) 1 st)).memory = stored.memory := memory
  have sameSegments : ((execute (.push (.reg register)) 1 st)).segments = stored.segments := segments
  have heap : MachineHeap ((execute (.push (.reg register)) 1 st)) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields ((execute (.push (.reg register)) 1 st)) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval ((execute (.push (.reg register)) 1 st)) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic ((execute (.push (.reg register)) 1 st)) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := st.regs register)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := st.regs register)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := st.regs register)
  have native : CodeBytesLoaded image ((execute (.push (.reg register)) 1 st)) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image ((execute (.push (.reg register)) 1 st)) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image ((execute (.push (.reg register)) 1 st)) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx


theorem fullImage_register_push_byte_frame (register : Reg) (registerNe : register ≠ .sp) {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    ((execute (.push (.reg register)) 1 st)).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 lower
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,show (2 : Word) = BitVec.ofNat 16 2 by rfl,offset]
  rw [(fullImage_register_push_resources_frame register registerNe st).2.2.2.2.2.2.2.2]
  change (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.regs register)) address=st.memory address
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point];omega) (by rw [point];omega) (by rw [point];omega) outside

theorem fullImage_register_push_caller_word (register : Reg) (registerNe : register ≠ .sp) {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord ((execute (.push (.reg register)) 1 st)) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have first := fullImage_register_push_byte_frame register registerNe ss lower upper
    (address := physical (st.segments .ss) offset) (Or.inr (by rw [point];omega))
  have second := fullImage_register_push_byte_frame register registerNe ss lower upper
    (address := physical (st.segments .ss) offset+1) (Or.inr (by rw [next];omega))
  unfold loadWord read16
  change read16 ((execute (.push (.reg register)) 1 st)).memory (physical (st.segments .ss) offset)=read16 st.memory (physical (st.segments .ss) offset)
  unfold read16
  rw [first,second]

theorem fullImage_register_push_saved (register : Reg) (registerNe : register ≠ .sp) (st : State) :
    loadWord ((execute (.push (.reg register)) 1 st)) .ss (((execute (.push (.reg register)) 1 st)).regs .sp)=st.regs register := by
  cases register <;> first | exact False.elim (registerNe rfl) | exact write16_at _ _ _

end SlispCompiler.Correctness
