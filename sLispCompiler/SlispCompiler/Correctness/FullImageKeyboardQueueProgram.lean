import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SectorLisp.X86.ArchitectureCore

/- A concrete keyboard queue handler for the full image. It preserves the
actual saved INT return, rather than hardcoding the legacy return100.
Code is data for the proved 8086 model; no external executable is introduced.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

def fullImageKeyboardQueueSegment : Word := 0x3000

def fullImageKeyboardQueueBytes : List Nat :=
  [0x1e,0x57,0x0e,0x1f,0x8b,0x3e,0x00,0x01,0x8b,0x05,0x01,0xdf,0x89,0x3e,0x00,0x01,0x5f,0x1f,0xcf]

inductive FullImageKeyboardQueueSite where
  | saveDs | saveDi | pushCs | privateDs | cursor | key | advance | saveCursor | restoreDi | restoreDs | iret
  deriving DecidableEq, Repr

def fullImageKeyboardQueueOffset : FullImageKeyboardQueueSite → Nat
  | .saveDs => 0
  | .saveDi => 1
  | .pushCs => 2
  | .privateDs => 3
  | .cursor => 4
  | .key => 8
  | .advance => 10
  | .saveCursor => 12
  | .restoreDi => 16
  | .restoreDs => 17
  | .iret => 18

def fullImageKeyboardQueuePrefix : FullImageKeyboardQueueSite → List Nat
  | .saveDs => [30]
  | .saveDi => [87]
  | .pushCs => [14]
  | .privateDs => [31]
  | .cursor => [139, 62, 0, 1]
  | .key => [139, 5]
  | .advance => [1, 223]
  | .saveCursor => [137, 62, 0, 1]
  | .restoreDi => [95]
  | .restoreDs => [31]
  | .iret => [207]

def fullImageKeyboardQueueInstruction : FullImageKeyboardQueueSite → ArchitectureCore.Instruction
  | .saveDs => .base (.pushSegment .ds)
  | .saveDi => .base (.base (.base (.core (.push (.reg .di)))))
  | .pushCs => .base (.pushSegment .cs)
  | .privateDs => .base (.popSegment .ds)
  | .cursor => .base (.base (.base (.core (.mov (.reg .di) (.memory (eaOfCode 6 256 true))))))
  | .key => .base (.base (.base (.core (.mov (.reg .ax) (.memory (eaOfCode 5 0 false))))))
  | .advance => .base (.base (.base (.core (.alu .add (.reg .di) (.reg .bx)))))
  | .saveCursor => .base (.base (.base (.core (.mov (.memory (eaOfCode 6 256 true)) (.reg .di)))))
  | .restoreDi => .base (.base (.base (.core (.pop .di))))
  | .restoreDs => .base (.popSegment .ds)
  | .iret => .iret

def FullImageKeyboardQueueCodeLoaded (st : State) : Prop :=
  ∀ index : Nat, index<fullImageKeyboardQueueBytes.length →
    (st.memory (physical fullImageKeyboardQueueSegment (BitVec.ofNat 16 index))).toNat=
      (fullImageKeyboardQueueBytes[index]?).getD 0

/-- The queue is initial RAM data, not a completed BIOS/Lisp execution. -/
def FullImageKeyboardQueueRep (st : State) (world : BiosWorld) (cursor : Word) : Prop :=
  loadWord {st with segments := fun _ => fullImageKeyboardQueueSegment} .ds 256=cursor ∧
  512≤cursor.toNat ∧ cursor.toNat+2*world.keys.length≤65534 ∧
  ∀ index key, world.keys[index]?=some key →
    read16 st.memory (physical fullImageKeyboardQueueSegment (cursor+BitVec.ofNat 16 (2*index)))=key.word

theorem fullImage_keyboard_queue_program_length : fullImageKeyboardQueueBytes.length=19 := by decide

theorem fullImage_keyboard_queue_site_window (site : FullImageKeyboardQueueSite) :
    (fullImageKeyboardQueueBytes.drop (fullImageKeyboardQueueOffset site)).take
      (fullImageKeyboardQueuePrefix site).length=fullImageKeyboardQueuePrefix site := by cases site <;> rfl

theorem fullImage_keyboard_queue_site_decode (site : FullImageKeyboardQueueSite) (suffix : List Nat) :
    ArchitectureCore.decode (fullImageKeyboardQueuePrefix site++suffix)=
      some (fullImageKeyboardQueueInstruction site,(fullImageKeyboardQueuePrefix site).length) := by
  cases site <;> cases suffix <;> rfl

private theorem take_range_six (count : Nat) (bound : count≤6) :
    (List.range 6).take count=List.range count := by
  have casesCount : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 ∨ count=5 ∨ count=6 := by omega
  rcases casesCount with h | h | h | h | h | h | h <;> subst count <;> rfl

/-- Only the consumed bytes are constrained; arbitrary suffix bytes remain free. -/
theorem fullImage_keyboard_queue_fetch_prefix {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (offset count : Nat) (entry : st.ip=BitVec.ofNat 16 offset)
    (short : count≤6) (inside : offset+count≤fullImageKeyboardQueueBytes.length) :
    (fetch st).take count=(List.range count).map
      (fun index => (fullImageKeyboardQueueBytes[offset+index]?).getD 0) := by
  unfold fetch
  rw [← List.map_take,take_range_six count short]
  apply List.map_congr_left
  intro index member
  have h := List.mem_range.mp member
  have address : st.ip+BitVec.ofNat 16 index=BitVec.ofNat 16 (offset+index) := by rw [entry];exact BitVec.ofNat_add_ofNat _ _
  rw [address,cs]
  exact loaded (offset+index) (by omega)

theorem fullImage_keyboard_queue_loaded_site_decode {st : State} (site : FullImageKeyboardQueueSite)
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (entry : st.ip=BitVec.ofNat 16 (fullImageKeyboardQueueOffset site)) :
    ArchitectureCore.decode (fetch st)=some (fullImageKeyboardQueueInstruction site,(fullImageKeyboardQueuePrefix site).length) := by
  have short : (fullImageKeyboardQueuePrefix site).length≤6 := by cases site <;> decide
  have bound : fullImageKeyboardQueueOffset site+(fullImageKeyboardQueuePrefix site).length≤fullImageKeyboardQueueBytes.length := by cases site <;> decide
  have selected := fullImage_keyboard_queue_fetch_prefix loaded cs _ _ entry short bound
  have mapped : (List.range (fullImageKeyboardQueuePrefix site).length).map
      (fun index => (fullImageKeyboardQueueBytes[fullImageKeyboardQueueOffset site+index]?).getD 0)=fullImageKeyboardQueuePrefix site := by cases site <;> rfl
  rw [mapped] at selected
  have decoded := fullImage_keyboard_queue_site_decode site ((fetch st).drop (fullImageKeyboardQueuePrefix site).length)
  have joined : fullImageKeyboardQueuePrefix site++(fetch st).drop (fullImageKeyboardQueuePrefix site).length=fetch st := by
    calc
      _ = (fetch st).take (fullImageKeyboardQueuePrefix site).length++(fetch st).drop (fullImageKeyboardQueuePrefix site).length := congrArg (fun head => head++(fetch st).drop (fullImageKeyboardQueuePrefix site).length) selected.symm
      _ = _ := List.take_append_drop _ _
  rw [joined] at decoded
  exact decoded
end SlispCompiler.Correctness
