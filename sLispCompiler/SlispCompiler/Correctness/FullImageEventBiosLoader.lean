import SlispCompiler.Correctness.FullImageLoaderKeyboardBoundaryEvidence
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Explicit event BIOS profile with the already proved queue handler and
   initial key RAM. The old intercepted-INT harness loader is preserved.
   Code and input data are defined, not assumed loaded or successfully run.
   Aided by Muse Spark and Codex. -/
def fullImageEventBiosMemory (base : Memory) (world : BiosWorld) : Memory := fun point =>
  let n := point.toNat
  if 88≤n ∧ n<92 then
    BitVec.ofNat 8 ((([0,0,0,48] : List Nat)[n-88]?).getD 0)
  else if 196608≤n ∧ n<196627 then
    BitVec.ofNat 8 ((fullImageKeyboardQueueBytes[n-196608]?).getD 0)
  else if n=196864 then 0
  else if n=196865 then 2
  else if 197120≤n ∧ n<262142 then
    let key := world.keys[(n-197120)/2]?
    let word := (key.map (fun key => key.word)).getD 0
    BitVec.ofNat 8 (if (n-197120)%2=0 then word.toNat else word.toNat/256)
  else base point

def loadEventBiosImage (image : Image) (world : BiosWorld) : State :=
  setMemory (loadBiosImage image) (fullImageEventBiosMemory (loadBiosImage image).memory world)

theorem loadEventBiosImage_registers (image : Image) (world : BiosWorld) :
    (loadEventBiosImage image world).regs=(loadBiosImage image).regs ∧
    (loadEventBiosImage image world).segments=(loadBiosImage image).segments ∧
    (loadEventBiosImage image world).ip=(loadBiosImage image).ip ∧
    (loadEventBiosImage image world).flags=(loadBiosImage image).flags := ⟨rfl,rfl,rfl,rfl⟩

theorem loadEventBiosImage_keyboard_vector (image : Image) (world : BiosWorld) :
    FullImageKeyboardQueueVectorLoaded (loadEventBiosImage image world) := by
  constructor <;> simp [loadEventBiosImage,setMemory,fullImageEventBiosMemory,read16,fullImageKeyboardQueueSegment]

theorem fullImageEventBiosMemory_outside (base : Memory) (world : BiosWorld) (point : Address)
    (vector : point.toNat<88 ∨ 92≤point.toNat)
    (privateRegion : point.toNat<196608 ∨ 262142≤point.toNat) :
    fullImageEventBiosMemory base world point=base point := by
  have outsideVector : ¬ (88≤point.toNat ∧ point.toNat<92) := by omega
  have outsideCode : ¬ (196608≤point.toNat ∧ point.toNat<196627) := by omega
  have cursor0 : point.toNat≠196864 := by omega
  have cursor1 : point.toNat≠196865 := by omega
  have outsideKeys : ¬ (197120≤point.toNat ∧ point.toNat<262142) := by omega
  simp [fullImageEventBiosMemory,outsideVector,outsideCode,cursor0,cursor1,outsideKeys]

theorem loadEventBiosImage_teletype_stub (image : Image) (world : BiosWorld) :
    FullImageTeletypeStubLoaded (loadEventBiosImage image world) := by
  have old := fullImage_teletype_stub_loader image
  constructor
  · change fullImageEventBiosMemory (loadBiosImage image).memory world 64=0
    rw [fullImageEventBiosMemory_outside _ _ _ (Or.inl (by decide)) (Or.inl (by decide))];exact old.vector0
  · change fullImageEventBiosMemory (loadBiosImage image).memory world 65=2
    rw [fullImageEventBiosMemory_outside _ _ _ (Or.inl (by decide)) (Or.inl (by decide))];exact old.vector1
  · change fullImageEventBiosMemory (loadBiosImage image).memory world 66=0
    rw [fullImageEventBiosMemory_outside _ _ _ (Or.inl (by decide)) (Or.inl (by decide))];exact old.vector2
  · change fullImageEventBiosMemory (loadBiosImage image).memory world 67=0xf0
    rw [fullImageEventBiosMemory_outside _ _ _ (Or.inl (by decide)) (Or.inl (by decide))];exact old.vector3
  · change fullImageEventBiosMemory (loadBiosImage image).memory world (physical 0xf000 512)=0xcf
    rw [fullImageEventBiosMemory_outside _ _ _ (Or.inr (by decide)) (Or.inr (by decide))];exact old.stub
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.loadEventBiosImage_registers
#print axioms SlispCompiler.Correctness.loadEventBiosImage_keyboard_vector
#print axioms SlispCompiler.Correctness.fullImageEventBiosMemory_outside
#print axioms SlispCompiler.Correctness.loadEventBiosImage_teletype_stub
