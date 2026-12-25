import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageFreshPushDiResources
import SlispCompiler.Correctness.FullImageEvconCallResources

/- The actual two-byte stack boundary is a local RAM invariant, separate
from mutable heap contents. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The guard reads this current DS word, not an entire initial data image. -/
def FullImageStackBoundary (machine : State) : Prop :=
  loadWord machine .ds (BitVec.ofNat 16 65532)=BitVec.ofNat 16 16416

/-- The unchanged initial loader/data certificate establishes the boundary. -/
theorem fullCompile_initial_stack_boundary {text : String} {image : Image} {machine : State}
    (compiled : Full.compile text=.ok image) (data : DataBytesLoaded image machine)
    (ds : machine.segments .ds=BitVec.ofNat 16 image.layout.segment) :
    FullImageStackBoundary machine :=
  fullCompile_gc_guard_boundary_word compiled data ds

theorem FullImageStackBoundary.readonly {before out : State}
    (boundary : FullImageStackBoundary before) (memory : out.memory=before.memory)
    (segments : out.segments=before.segments) : FullImageStackBoundary out := by
  unfold FullImageStackBoundary loadWord at *
  rw [memory,segments]
  exact boundary

/-- Every legal low stack store leaves both current boundary bytes intact. -/
theorem FullImageStackBoundary.stack_store {machine : State} {offset value : Word}
    (boundary : FullImageStackBoundary machine) (ds : machine.segments .ds=0x7c0)
    (ss : machine.segments .ss=0x7c0) (upper : offset.toNat+1<32768) :
    FullImageStackBoundary (storeWord machine .ss offset value) := by
  have address : (physical 0x7c0 offset).toNat=31744+offset.toNat := physical_boot_toNat offset
  have next : (physical 0x7c0 offset+1).toNat=31745+offset.toNat := by
    have one : (1 : Address).toNat=1 := by rfl
    simp only [BitVec.toNat_add,address,one]
    have := offset.isLt
    omega
  have point : (physical 0x7c0 (BitVec.ofNat 16 65532)).toNat=97276 := by decide
  have pointNext : (physical 0x7c0 (BitVec.ofNat 16 65532)+1).toNat=97277 := by decide
  have frame := read16_frame (m:=machine.memory) (a:=physical 0x7c0 offset)
    (p:=physical 0x7c0 (BitVec.ofNat 16 65532)) (v:=value)
    (by intro eq;have h:=congrArg BitVec.toNat eq;rw [point,address] at h;omega)
    (by intro eq;have h:=congrArg BitVec.toNat eq;rw [point,next] at h;omega)
    (by intro eq;have h:=congrArg BitVec.toNat eq;rw [pointNext,address] at h;omega)
    (by intro eq;have h:=congrArg BitVec.toNat eq;rw [pointNext,next] at h;omega)
  unfold FullImageStackBoundary loadWord storeWord setMemory
  simp only [ds,ss]
  rw [frame]
  simpa only [FullImageStackBoundary,loadWord,ds] using boundary

theorem FullImageStackBoundary.fresh_push_di {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic machine limit reserve environment)
    (boundary : FullImageStackBoundary machine) (lower : 2≤(machine.regs .sp).toNat) :
    FullImageStackBoundary (fullImageFreshPushDiArch machine) := by
  have offset : (machine.regs .sp-2).toNat=(machine.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have stored := boundary.stack_store pre.representation.runtime.evaluation.heap.ds
    (by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl)
    (offset:=machine.regs .sp-2) (value:=machine.regs .di) (by rw [offset];have := pre.room.upper;omega)
  exact stored

theorem FullImageStackBoundary.evcon_call {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic machine limit reserve environment)
    (boundary : FullImageStackBoundary machine) (lower : 2≤(machine.regs .sp).toNat) :
    FullImageStackBoundary (fullImageEvconCallArch machine) := by
  have offset : (machine.regs .sp-2).toNat=(machine.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have stored := boundary.stack_store pre.representation.runtime.evaluation.heap.ds
    (by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl)
    (offset:=machine.regs .sp-2) (value:=machine.ip+3) (by rw [offset];have := pre.room.upper;omega)
  exact stored

/-- The actual current boundary word and SP floor determine guard carry. -/
theorem fullImage_gc_guard_cmp_live_carry
    (profiles : Intel8086.ExecutionData.Profiles) (cursor : Word)
    (before : Intel8086.InputControl.State Memory)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (floor : 16416≤(before.bus.machine.arch.regs .sp).toNat) :
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.flags.carry=false := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles cursor before).1,fullImageGc_guard_cmp_arch]
  change decide ((before.bus.machine.arch.regs .sp).toNat <
    (fullImageGcGuardBoundaryWord before.bus.machine.arch).toNat)=false
  rw [show fullImageGcGuardBoundaryWord before.bus.machine.arch=BitVec.ofNat 16 16416 from boundary]
  simp [show ¬(before.bus.machine.arch.regs .sp).toNat<16416 by omega]
end SlispCompiler.Correctness
