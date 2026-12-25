import SlispCompiler.Correctness.FullImageRead20SourceKeyboardStoreExchange
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- The actual store leaves the compiler buffer word live under the independent
DI capacity bound. Aided by Muse Spark and Codex. -/
theorem fullImage_read20_stos_boundary_word {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : ArchitecturalState} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (capacity : (st.regs .di).toNat≤65528) :
    SectorLisp.X86.loadWord (SectorLisp.X86.getTokenStore st) .ds 0xfffe=SectorLisp.X86.loadWord st .ds 0xfffe := by
  have ds : st.segments .ds=0x7c0 := by rw [pre.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have es : st.segments .es=0x7c0 := by rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have point : (SectorLisp.X86.physical (st.segments .ds) 0xfffe).toNat=97278 := by rw [ds];decide
  have next : (SectorLisp.X86.physical (st.segments .ds) 0xfffe+1).toNat=97279 := by rw [ds];decide
  have target : (SectorLisp.X86.physical (st.segments .es) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by rw [es,SectorLisp.X86.physical_boot_toNat]
  have first : SectorLisp.X86.physical (st.segments .ds) 0xfffe≠SectorLisp.X86.physical (st.segments .es) (st.regs .di) := by
    intro same;have n:=congrArg BitVec.toNat same;rw [point,target] at n;omega
  have second : SectorLisp.X86.physical (st.segments .ds) 0xfffe+1≠SectorLisp.X86.physical (st.segments .es) (st.regs .di) := by
    intro same;have n:=congrArg BitVec.toNat same;rw [next,target] at n;omega
  change SectorLisp.X86.read16 (SectorLisp.X86.getTokenStore st).memory (SectorLisp.X86.physical (st.segments .ds) 0xfffe)=_
  unfold SectorLisp.X86.loadWord SectorLisp.X86.read16
  rw [SectorLisp.X86.get_token_store_byte_frame first,SectorLisp.X86.get_token_store_byte_frame second]
theorem fullImage_read20_store_exchange_boundary_word {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : ArchitecturalState} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (capacity : (st.regs .di).toNat≤65528) :
    SectorLisp.X86.loadWord (fullImageRead20XchgArch (SectorLisp.X86.getTokenStore st)) .ds 0xfffe=SectorLisp.X86.loadWord st .ds 0xfffe := by
  change SectorLisp.X86.loadWord (SectorLisp.X86.getTokenStore st) .ds 0xfffe=_
  exact fullImage_read20_stos_boundary_word compiled pre capacity
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_boundary_word
#print axioms SlispCompiler.Correctness.fullImage_read20_store_exchange_boundary_word
