import SlispCompiler.Correctness.LoaderMemory
import SectorLisp.X86.BiosFirmwareWitness

/- Exact declared test BIOS vector/stub bytes, not a completed printer history.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

structure FullImageTeletypeStubLoaded (st : State) : Prop where
  vector0 : st.memory 64=0
  vector1 : st.memory 65=2
  vector2 : st.memory 66=0
  vector3 : st.memory 67=0xf0
  stub : st.memory (physical 0xf000 512)=0xcf

theorem fullImage_teletype_stub_loader (image : Image) : FullImageTeletypeStubLoaded (loadBiosImage image) := by
  constructor <;> simp [loadBiosImage,setMemory,write16,storeByte,physical]

theorem FullImageTeletypeStubLoaded.memory_frame {st out : State}
    (loaded : FullImageTeletypeStubLoaded st) (same : out.memory=st.memory) : FullImageTeletypeStubLoaded out := by
  constructor <;> rw [same]
  · exact loaded.vector0
  · exact loaded.vector1
  · exact loaded.vector2
  · exact loaded.vector3
  · exact loaded.stub

theorem fullImage_teletype_stub_stack_store {st : State} {offset : Word}
    (loaded : FullImageTeletypeStubLoaded st) (ss : st.segments .ss=0x7c0)
    (upper : offset.toNat+1<32768) (value : Word) :
    FullImageTeletypeStubLoaded (storeWord st .ss offset value) := by
  have frame (p : Address) (outside : p.toNat<31744 ∨ 64512≤p.toNat) :
      (storeWord st .ss offset value).memory p=st.memory p := by
    change write16 st.memory (physical (st.segments .ss) offset) value p=st.memory p
    have address : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
    exact write16_interval_frame (lower:=31744) (upper:=64512) (by rw [address];omega)
      (by rw [address];omega) (by rw [address];omega) outside
  constructor
  · rw [frame _ (Or.inl (by decide))];exact loaded.vector0
  · rw [frame _ (Or.inl (by decide))];exact loaded.vector1
  · rw [frame _ (Or.inl (by decide))];exact loaded.vector2
  · rw [frame _ (Or.inl (by decide))];exact loaded.vector3
  · rw [frame _ (Or.inr (by decide))];exact loaded.stub

theorem fullImage_teletype_stub_interrupt {st : State} (loaded : FullImageTeletypeStubLoaded st)
    (layout : InterruptLayout st) (vector : Byte) (length : Nat) (image : Word) :
    FullImageTeletypeStubLoaded (interruptData st vector length image) := by
  have lower := layout.lower
  have upper := layout.upper
  constructor
  · rw [interrupt_byte_frame layout vector length image (Or.inl (by change 64<_;omega))];exact loaded.vector0
  · rw [interrupt_byte_frame layout vector length image (Or.inl (by change 65<_;omega))];exact loaded.vector1
  · rw [interrupt_byte_frame layout vector length image (Or.inl (by change 66<_;omega))];exact loaded.vector2
  · rw [interrupt_byte_frame layout vector length image (Or.inl (by change 67<_;omega))];exact loaded.vector3
  · rw [interrupt_byte_frame layout vector length image (Or.inr (by change _≤983552;omega))];exact loaded.stub

end SlispCompiler.Correctness
