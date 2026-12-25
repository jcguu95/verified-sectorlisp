import SlispCompiler.Correctness.FullImageKeyboardCallerByteFrame
import SlispCompiler.Correctness.FullImageNativeCallCacheViewEvents
import SlispCompiler.Correctness.FullImageScratchExecutionFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Transport actual scanner memory frames without replacing a machine state.
   The keyboard cursor exception remains separate from charged stack scratch.
   Aided by Muse Spark and Codex. -/
theorem FullImageKeyboardMemoryFrame.source_readonly {before middle out : State}
    (frame : FullImageKeyboardMemoryFrame before middle)
    (memory : out.memory=middle.memory) (segments : out.segments=middle.segments) :
    FullImageKeyboardMemoryFrame before out :=
  ⟨segments.trans frame.segments,fun point privateOutside stackOutside =>
    (congrFun memory point).trans (frame.bytes point privateOutside stackOutside)⟩

theorem FullImageKeyboardMemoryFrame.source_call {before middle out : State} {site target : Nat}
    (frame : FullImageKeyboardMemoryFrame before middle)
    (actual : out=nativeNearCallState middle site target)
    (ss : middle.segments .ss=0x7c0) (lower : 2≤(middle.regs .sp).toNat)
    (stack : middle.regs .sp=before.regs .sp) : FullImageKeyboardMemoryFrame before out := by
  subst out
  refine ⟨(show (nativeNearCallState middle site target).segments=middle.segments from rfl).trans frame.segments,?_⟩
  intro point privateOutside stackOutside
  have offset : (middle.regs .sp-2).toNat=(middle.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (middle.segments .ss) (middle.regs .sp-2)).toNat=31744+(middle.regs .sp).toNat-2 := by
    rw [ss,physical_boot_toNat,offset];omega
  have near : (nativeNearCallState middle site target).memory point=middle.memory point := by
    change write16 middle.memory (physical (middle.segments .ss) (middle.regs .sp-2)) _ point=_
    exact write16_interval_frame (lower:=31744+(middle.regs .sp).toNat-2)
      (upper:=31744+(middle.regs .sp).toNat)
      (by rw [address];omega) (by rw [address];omega) (by rw [address];omega)
      (by rw [stack];rcases stackOutside with left|right;exact Or.inl (by omega);exact Or.inr right)
  exact near.trans (frame.bytes point privateOutside stackOutside)

theorem fullImage_getToken_echo_frame_from_scratch {before out : State}
    (frame : FullImageScratchFrame before out 6) : FullImageEchoMemoryFrame before out :=
  ⟨frame.segments,frame.bytes⟩

theorem FullImageEchoMemoryFrame.source_readonly {before middle out : State}
    (frame : FullImageEchoMemoryFrame before middle)
    (memory : out.memory=middle.memory) (segments : out.segments=middle.segments) :
    FullImageEchoMemoryFrame before out :=
  ⟨segments.trans frame.segments,fun point outside =>
    (congrFun memory point).trans (frame.bytes point outside)⟩

theorem FullImageEchoMemoryFrame.source_prefix {before middle out : State}
    (frame : FullImageEchoMemoryFrame middle out)
    (memory : middle.memory=before.memory) (segments : middle.segments=before.segments)
    (stack : middle.regs .sp=before.regs .sp) : FullImageEchoMemoryFrame before out := by
  refine ⟨frame.segments.trans segments,?_⟩
  intro point outside
  exact (frame.bytes point (by rw [stack];exact outside)).trans (congrFun memory point)

theorem FullImageEchoMemoryFrame.source_trans {before middle out : State}
    (first : FullImageEchoMemoryFrame before middle)
    (last : FullImageEchoMemoryFrame middle out)
    (stack : middle.regs .sp=before.regs .sp) : FullImageEchoMemoryFrame before out := by
  refine ⟨last.segments.trans first.segments,?_⟩
  intro point outside
  exact (last.bytes point (by rw [stack];exact outside)).trans (first.bytes point outside)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.source_readonly
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.source_call
#print axioms SlispCompiler.Correctness.fullImage_getToken_echo_frame_from_scratch
#print axioms SlispCompiler.Correctness.FullImageEchoMemoryFrame.source_readonly
#print axioms SlispCompiler.Correctness.FullImageEchoMemoryFrame.source_prefix
#print axioms SlispCompiler.Correctness.FullImageEchoMemoryFrame.source_trans
