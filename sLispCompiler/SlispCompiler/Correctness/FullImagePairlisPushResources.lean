import SlispCompiler.Correctness.FullImagePairlisPushEvents
import SlispCompiler.Correctness.FullImageApplyLambdaResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A real queued instruction boundary, with its retained opcode and cursor. -/
structure FullImagePairlisQueuedQuiet (before final : InputControl.State SectorLisp.X86.Memory)
    (opcode : SectorLisp.Intel8086.Byte) (entry cursor : SectorLisp.X86.Word) : Prop where
  world : final.world = final.bus.machine.arch.memory
  inputs : final.inputs = before.inputs
  queue : final.bus.machine.prefetch.bytes = [opcode]
  cursor : final.bus.machine.prefetch.nextOffset = cursor
  entry : final.bus.machine.arch.ip = entry
  owner : final.bus.machine.busOwner = .cpu
  running : final.bus.machine.mode = .running
  noReset : final.inputs.reset = false
  previousReset : final.previousReset = false
  boundary : final.phase = .boundary
  idle : final.bus.cycleActive = false
  acknowledge : final.bus.acknowledge = none
  unlocked : final.bus.machine.locked = false
  noNmi : final.bus.machine.pending.nmi = false
  noIntr : final.inputs.intr = false
  noTrap : final.bus.machine.arch.flags.trap = false
  noGrant : BusControl.grantDecision final.bus final.inputs.hold = none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags
    final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext

theorem fullImage_pairlis_push_frame (st : State) :
    (gcFresh308After st).regs .sp = st.regs .sp-2 ∧
    (gcFresh308After st).regs .dx = st.regs .dx ∧
    (gcFresh308After st).regs .si = st.regs .si ∧
    (gcFresh308After st).regs .cx = st.regs .cx ∧
    (gcFresh308After st).regs .bx = st.regs .bx ∧
    (gcFresh308After st).regs .bp = st.regs .bp ∧
    (gcFresh308After st).segments = st.segments ∧
    (gcFresh308After st).flags = st.flags ∧
    (gcFresh308After st).memory = (storeWord st .ss (st.regs .sp-2) (fullImageGcFreshPushValue st)).memory :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The exact two real stack bytes are charged to the common reserve. -/
theorem fullImage_pairlis_push_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 2+childReserve ≤ reserve) :
    FullImageCallPre image semantic (gcFresh308After st) limit childReserve environment := by
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory⟩ := fullImage_pairlis_push_frame st
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) (fullImageGcFreshPushValue st)
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : (gcFresh308After st).memory = stored.memory := memory
  have sameSegments : (gcFresh308After st).segments = stored.segments := segments
  have heap : MachineHeap (gcFresh308After st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (gcFresh308After st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (gcFresh308After st) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic (gcFresh308After st) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := fullImageGcFreshPushValue st)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := fullImageGcFreshPushValue st)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := fullImageGcFreshPushValue st)
  have native : CodeBytesLoaded image (gcFresh308After st) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image (gcFresh308After st) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image (gcFresh308After st) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx


theorem fullImage_pairlis_push_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisPushReturned profiles before).bus
      (fullImagePairlisPushReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisPushReturned,InputControl.afterInstruction,fullImagePairlisPushRetired,
    ExecutionPhases.retire,fullImagePairlisPushWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,
    fullImagePairlisPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
    fullImagePairlisPushDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_pairlis_push_decision (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisPushReturned profiles before).bus.machine.arch.flags
      (fullImagePairlisPushReturned profiles before).bus.machine.pending
      (fullImagePairlisPushReturned profiles before).bus.machine.recognition
      (fullImagePairlisPushReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisPushReturned,InputControl.afterInstruction,fullImagePairlisPushRetired,ExecutionPhases.retire,
      fullImagePairlisPushWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,
      fullImagePairlisPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
      fullImagePairlisPushDecoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.windowFor,Retirement.trapAt,gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
      SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,
      SectorLisp.X86.setMemory,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_pairlis_push_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (quiet : FullImagePairlisLodsQuiet before before) :
    FullImagePairlisQueuedQuiet before (fullImagePairlisPushReturned profiles before) 0x8b 351 352 := by
  have ip : (fullImagePairlisPushReturned profiles before).bus.machine.arch.ip = 351 := by
    rw [fullImage_pairlis_push_returned_arch]
    change before.bus.machine.arch.ip+2 = 351
    rw [quiet.entry];rfl
  exact {
    world := rfl,inputs := rfl,queue := by change [BusAccess.highByte (0x8b31 : SectorLisp.X86.Word)] = [0x8b];decide,
    cursor := rfl,entry := ip,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,
    unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_pairlis_push_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_pairlis_push_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }

/-- Real PUSH source value is the represented parameter cdr. -/
theorem fullImage_pairlis_push_value {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {parameters p ps : Ptr} (rep : EvalMemoryRep semantic.eval st)
    (cell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (word : st.regs .di = encodePtr parameters) (bx : st.regs .bx = 2) :
    fullImageGcFreshPushValue st = encodePtr ps := by
  have fields : MachineCell st (encodePtr parameters) (encodePtr p) (encodePtr ps) := by
    cases parameters with
    | atom symbol => cases cell
    | cell address => exact rep.heap.encoded address p ps cell
  change read16 st.memory (physical (st.segments .ds) (st.regs .bx+st.regs .di+0)) = _
  rw [word,bx]
  have zero : (2 : SectorLisp.X86.Word)+encodePtr parameters+0 = (2 : SectorLisp.X86.Word)+encodePtr parameters := by simp
  rw [zero,BitVec.add_comm]
  exact fields.2

theorem fullImage_pairlis_push_saved_value (st : State) :
    loadWord (gcFresh308After st) .ss ((gcFresh308After st).regs .sp) = fullImageGcFreshPushValue st := by
  change read16 (fullImageGcFreshPushWorld st) (physical (st.segments .ss) (st.regs .sp-2)) = _
  rw [fullImageGcFreshPushWorld,write16_at]

/-- The caller-owned higher stack words survive the exact two-byte store. -/
theorem fullImage_pairlis_push_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : SectorLisp.X86.Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (gcFresh308After st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 lower
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,show (2 : SectorLisp.X86.Word) = BitVec.ofNat 16 2 by rfl,offset]
  change (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (fullImageGcFreshPushValue st)) address = _
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point];omega) (by rw [point];omega) (by rw [point];omega) outside

theorem fullImage_pairlis_push_caller_word {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {offset : SectorLisp.X86.Word} (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (gcFresh308After st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have first := fullImage_pairlis_push_byte_frame ss lower upper (address := physical (st.segments .ss) offset) (Or.inr (by rw [point];omega))
  have second := fullImage_pairlis_push_byte_frame ss lower upper (address := physical (st.segments .ss) offset+1) (Or.inr (by rw [next];omega))
  unfold loadWord read16
  change _ = _
  rw [show (gcFresh308After st).segments = st.segments from rfl,first,second]

end SlispCompiler.Correctness
