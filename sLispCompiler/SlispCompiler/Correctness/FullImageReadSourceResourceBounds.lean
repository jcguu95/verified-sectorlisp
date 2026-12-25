import SlispCompiler.Correctness.FullImageReadSourceGlobalBufferBounds
import SlispCompiler.Correctness.FullImageRead22FinishCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Derive heap monotonicity and native finish bounds from original READ source.
The actual full-image buffer interval stays explicit. aided by Muse Spark and Codex. -/
theorem fullImage_read_source_heap_monotone {policy : AssemblyConcrete.StackPolicy} {limit reserve symbol : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr} {events : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output result events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read) : input.eval.data.next≤output.eval.data.next := by
  cases source with
  | resolve actual lookup child => rw [kind] at actual;cases actual
  | eq actual fields tailFields => rw [kind] at actual;cases actual
  | cons actual fields tailFields capacity => rw [kind] at actual;cases actual
  | atom actual fields => rw [kind] at actual;cases actual
  | car actual fields object => rw [kind] at actual;cases actual
  | cdr actual fields object => rw [kind] at actual;cases actual
  | read actual fields fits bounds =>
    obtain ⟨budget,certificate,covered⟩ := fits
    cases certificate with
    | realized fetched reader =>
      exact (AssemblyReader.read_heap_frame (AssemblyReader.read_stack_semantics reader)).1
  | print actual fields fits => rw [kind] at actual;cases actual

theorem fullImage_read_source_first_byte_bounds {policy : AssemblyConcrete.StackPolicy} {limit reserve symbol : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr} {events : List SectorLisp.X86.BiosEvent}
    {before : ArchitecturalState}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output result events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (bufferRoom : 32768+4*output.eval.data.next+input.eval.world.keys.length+1≤65528)
    (destination : before.regs .di=SectorLisp.X86.encodeCell input.eval.data.next+1)
    (buffer : SectorLisp.X86.loadWord before .ds 0xfffe=BitVec.ofNat 16 65528) :
    input.eval.data.next≤8189 ∧ 32768+4*input.eval.data.next≤65528 ∧
    (before.regs .di).toNat=32768+4*input.eval.data.next+1 ∧
    32768+4*input.eval.data.next≤(before.regs .di).toNat ∧ (before.regs .di).toNat<65532 ∧
    (before.regs .di).toNat≤(SectorLisp.X86.loadWord before .ds 0xfffe).toNat ∧
    SectorLisp.X86.conditionHolds (nativeGetTokenBufferCompared before).flags .above=false :=
  fullImage_read_first_byte_global_buffer_bounds (fullImage_read_source_heap_monotone source kind) bufferRoom destination buffer

theorem fullImage_read_source_child_return_room {image : Image} {input : AssemblyConcrete.RuntimeEvalState}
    {before child : ArchitecturalState} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image input before limit reserve environment) (covered : 2≤reserve)
    (stack : child.regs .sp=before.regs .sp-2) : (child.regs .sp).toNat+3<32768 := by
  have exactStack := AssemblyConcrete.stack_reserve_child_word (child:=0) (offset:=2) (by omega) pre.room.lower stack
  rw [exactStack.1]
  have upper := pre.room.upper
  omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_source_heap_monotone
#print axioms SlispCompiler.Correctness.fullImage_read_source_first_byte_bounds
#print axioms SlispCompiler.Correctness.fullImage_read_source_child_return_room
