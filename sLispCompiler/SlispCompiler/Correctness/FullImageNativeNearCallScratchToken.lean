import SlispCompiler.Correctness.FullImageNativeCallLiveExecutionResourceBiosEvents
import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Real near-CALL writes its site+3 return word below SP and preserves
   every high scratch token byte and NUL. Aided by Muse Spark and Codex. -/
theorem fullImage_native_near_call_scratch_token {before : State} {site callee scratch : Nat} {token : List Byte}
    (ss : before.segments .ss=0x7c0) (ds : before.segments .ds=0x7c0)
    (lower : 2≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (high : 32768≤scratch) (represented : ScratchTokenRep before scratch token) :
    ScratchTokenRep (nativeNearCallState before site callee) scratch token := by
  have stack : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+(before.regs .sp).toNat-2 := by rw [ss,physical_boot_toNat,stack];omega
  have byte (offset : Nat) (low : scratch≤offset) (bound : offset<65536) :
      (nativeNearCallState before site callee).memory (physical (before.segments .ds) (BitVec.ofNat 16 offset))=
        before.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset)) := by
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) (BitVec.ofNat 16 (site+3))
      (physical (before.segments .ds) (BitVec.ofNat 16 offset))=_
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
      rw [ds,physical_boot_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact write16_interval_frame (lower := 31744+(before.regs .sp).toNat-2)
      (upper := 31744+(before.regs .sp).toNat)
      (by rw [address];omega) (by rw [address];omega) (by rw [address];omega)
      (Or.inr (by rw [point];omega))
  have segments : (nativeNearCallState before site callee).segments=before.segments := rfl
  refine ⟨represented.bound,represented.nonzero,?_,?_⟩
  · intro i inside
    rw [segments,byte (scratch+i) (by omega) (by have bound := represented.bound;omega)]
    exact represented.bytes i inside
  · rw [segments,byte (scratch+token.length) (by omega) represented.bound]
    exact represented.terminator

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_near_call_scratch_token
