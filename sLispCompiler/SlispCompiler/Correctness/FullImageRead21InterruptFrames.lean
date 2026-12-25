import SlispCompiler.Correctness.FullImageRead21SourceKeyboardIntRetire
import SlispCompiler.Correctness.FullImageInterruptScratchExecutionResources
import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueEnvironmentReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual INT16 frame protects high token RAM and private keyboard environment.
Aided by Muse Spark and Codex. -/
theorem fullImage_read21_interrupt_layout {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (covered : 6≤reserve) : InterruptLayout st :=
  ⟨by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl,
    by have lower := pre.room.lower;omega,pre.room.upper⟩

private theorem read21_interrupt_low_word {st : State} (layout : InterruptLayout st) (flags : Word)
    (point : Address) (low : point.toNat+1<31744) :
    read16 (interruptData st 0x16 2 flags).memory point=read16 st.memory point := by
  have next := address_next_toNat (show point.toNat+1<1048576 by omega)
  unfold read16
  rw [interrupt_byte_frame layout 0x16 2 flags (Or.inl (by omega)),
    interrupt_byte_frame layout 0x16 2 flags (Or.inl (by rw [next];omega))]

theorem FullImageKeyboardEnvironment.read21_interrupt {st : State} {world : BiosWorld} {cursor : Word}
    (keyboard : FullImageKeyboardEnvironment st world cursor) (layout : InterruptLayout st) (flags : Word) :
    FullImageKeyboardEnvironment (interruptData st 0x16 2 flags) world cursor := by
  refine ⟨fullImage_keyboard_queue_interrupt_rep keyboard.queue layout.ss flags,
    fullImage_keyboard_queue_interrupt_code keyboard.code layout.ss flags,?_,
    fullImage_teletype_stub_interrupt keyboard.stub layout 0x16 2 flags⟩
  unfold FullImageKeyboardQueueVectorLoaded
  rw [read21_interrupt_low_word layout flags 88 (by decide),read21_interrupt_low_word layout flags 90 (by decide)]
  exact keyboard.vector

theorem TokenPrefixRep.read21_interrupt {st : State} {scratch : Nat} {token : List Byte}
    (rep : TokenPrefixRep st scratch token) (layout : InterruptLayout st)
    (ds : st.segments .ds=0x7c0) (high : 32768≤scratch) (flags : Word) :
    TokenPrefixRep (interruptData st 0x16 2 flags) scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  have offset : scratch+i<65536 := by have h:=rep.bound;omega
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
    rw [ds,physical_boot_toNat];simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt offset,Nat.add_assoc]
  change (interruptData st 0x16 2 flags).memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i)))=token[i]
  rw [interrupt_byte_frame layout 0x16 2 flags (Or.inr (by rw [point];have h:=layout.upper;omega))]
  exact rep.bytes i inside

theorem fullImage_read21_interrupt_caller_word {st : State} (layout : InterruptLayout st) (flags : Word)
    (offset : Word) (above : (st.regs .sp).toNat≤offset.toNat) :
    loadWord (interruptData st 0x16 2 flags) .ss offset=loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [layout.ss,physical_boot_toNat]
  have next := address_next_toNat (show (physical (st.segments .ss) offset).toNat+1<1048576 by rw [point];have h:=offset.isLt;omega)
  unfold loadWord read16
  rw [interruptData_ss,interrupt_byte_frame layout 0x16 2 flags (Or.inr (by rw [point];omega)),
    interrupt_byte_frame layout 0x16 2 flags (Or.inr (by rw [next,point];omega))]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read21_interrupt_layout
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.read21_interrupt
#print axioms SlispCompiler.Correctness.TokenPrefixRep.read21_interrupt
#print axioms SlispCompiler.Correctness.fullImage_read21_interrupt_caller_word
