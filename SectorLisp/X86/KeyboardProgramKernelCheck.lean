import SectorLisp.X86.ArchitectureCore
import SectorLisp.X86.InterruptFrame

namespace SectorLisp.X86.FirmwareKeyboardProgramDraft

-- Source-only program/decode draft; no execution, queue service, or ABI theorem.
def keyboardSegment : Word := BitVec.ofNat 16 12288

def inputSegment : Word := BitVec.ofNat 16 32768

def bodyBytes : List Nat := [0x44, 0x44, 0x0e, 0x1f, 0x89, 0x36, 0x02, 0x01, 0x8b, 0x36, 0x00, 0x01, 0xb8, 0x00, 0x80, 0x50, 0x1f, 0xad, 0x0e, 0x1f, 0x89, 0x36, 0x00, 0x01, 0x89, 0x06, 0x04, 0x01, 0x8b, 0x36, 0x02, 0x01, 0xb8, 0x64, 0x00, 0x50, 0x8b, 0x06, 0x04, 0x01, 0x44, 0x44, 0x1f, 0x4c, 0x4c, 0x4c, 0x4c]

def programBytes : List Nat := bodyBytes ++ [0xcf]

-- Original caller conditions for later state proofs, not premises of byte decoding.
def KeyboardOriginalEntry (st : State) : Prop :=
  st.ip = BitVec.ofNat 16 98 ∧
  st.segments .ds = BitVec.ofNat 16 0x7c0 ∧
  st.segments .cs = BitVec.ofNat 16 0x7c0 ∧
  st.segments .ss = BitVec.ofNat 16 0x7c0 ∧
  st.flags.direction = false ∧ InterruptLayout st

inductive Site where
  | inc_sp_0
  | inc_sp_1
  | push_cs
  | pop_private_ds
  | save_si
  | load_cursor
  | load_input_segment
  | push_input_segment
  | pop_input_ds
  | load_key
  | push_private_cs
  | pop_private_ds_after_key
  | save_cursor
  | save_key
  | restore_si
  | load_return_ip
  | push_return_ip
  | restore_key
  | inc_sp_2
  | inc_sp_3
  | restore_ds
  | dec_sp_0
  | dec_sp_1
  | dec_sp_2
  | dec_sp_3
  | iret
  deriving DecidableEq, Repr

def siteOffset : Site → Nat
  | .inc_sp_0 => 0
  | .inc_sp_1 => 1
  | .push_cs => 2
  | .pop_private_ds => 3
  | .save_si => 4
  | .load_cursor => 8
  | .load_input_segment => 12
  | .push_input_segment => 15
  | .pop_input_ds => 16
  | .load_key => 17
  | .push_private_cs => 18
  | .pop_private_ds_after_key => 19
  | .save_cursor => 20
  | .save_key => 24
  | .restore_si => 28
  | .load_return_ip => 32
  | .push_return_ip => 35
  | .restore_key => 36
  | .inc_sp_2 => 40
  | .inc_sp_3 => 41
  | .restore_ds => 42
  | .dec_sp_0 => 43
  | .dec_sp_1 => 44
  | .dec_sp_2 => 45
  | .dec_sp_3 => 46
  | .iret => 47

def sitePrefix : Site → List Nat
  | .inc_sp_0 => [0x44]
  | .inc_sp_1 => [0x44]
  | .push_cs => [0x0e]
  | .pop_private_ds => [0x1f]
  | .save_si => [0x89, 0x36, 0x02, 0x01]
  | .load_cursor => [0x8b, 0x36, 0x00, 0x01]
  | .load_input_segment => [0xb8, 0x00, 0x80]
  | .push_input_segment => [0x50]
  | .pop_input_ds => [0x1f]
  | .load_key => [0xad]
  | .push_private_cs => [0x0e]
  | .pop_private_ds_after_key => [0x1f]
  | .save_cursor => [0x89, 0x36, 0x00, 0x01]
  | .save_key => [0x89, 0x06, 0x04, 0x01]
  | .restore_si => [0x8b, 0x36, 0x02, 0x01]
  | .load_return_ip => [0xb8, 0x64, 0x00]
  | .push_return_ip => [0x50]
  | .restore_key => [0x8b, 0x06, 0x04, 0x01]
  | .inc_sp_2 => [0x44]
  | .inc_sp_3 => [0x44]
  | .restore_ds => [0x1f]
  | .dec_sp_0 => [0x4c]
  | .dec_sp_1 => [0x4c]
  | .dec_sp_2 => [0x4c]
  | .dec_sp_3 => [0x4c]
  | .iret => [0xcf]

def siteLength (site : Site) : Nat := (sitePrefix site).length

private def direct (offset : Nat) : Operand :=
  .memory (eaOfCode 6 (BitVec.ofNat 16 offset) true)

private def core (instruction : SectorLisp.X86.Instruction) : ArchitectureCore.Instruction :=
  .base (.base (.base (.core instruction)))

private def logic (instruction : LogicCore.Instruction) : ArchitectureCore.Instruction :=
  .base (.base instruction)

def siteInstruction : Site → ArchitectureCore.Instruction
  | .inc_sp_0 => logic (.incWord .sp)
  | .inc_sp_1 => logic (.incWord .sp)
  | .push_cs => .base (.pushSegment .cs)
  | .pop_private_ds => .base (.popSegment .ds)
  | .save_si => core (.mov (direct 258) (.reg .si))
  | .load_cursor => core (.mov (.reg .si) (direct 256))
  | .load_input_segment => .base (.moveWordImmediate .ax inputSegment)
  | .push_input_segment => core (.push (.reg .ax))
  | .pop_input_ds => .base (.popSegment .ds)
  | .load_key => .base (.base (.base .lodsw))
  | .push_private_cs => .base (.pushSegment .cs)
  | .pop_private_ds_after_key => .base (.popSegment .ds)
  | .save_cursor => core (.mov (direct 256) (.reg .si))
  | .save_key => core (.mov (direct 260) (.reg .ax))
  | .restore_si => core (.mov (.reg .si) (direct 258))
  | .load_return_ip => .base (.moveWordImmediate .ax (BitVec.ofNat 16 100))
  | .push_return_ip => core (.push (.reg .ax))
  | .restore_key => core (.mov (.reg .ax) (direct 260))
  | .inc_sp_2 => logic (.incWord .sp)
  | .inc_sp_3 => logic (.incWord .sp)
  | .restore_ds => .base (.popSegment .ds)
  | .dec_sp_0 => logic (.decWord .sp)
  | .dec_sp_1 => logic (.decWord .sp)
  | .dec_sp_2 => logic (.decWord .sp)
  | .dec_sp_3 => logic (.decWord .sp)
  | .iret => .iret

theorem body_length : bodyBytes.length = 47 := by decide

theorem program_length : programBytes.length = 48 := by decide

theorem program_bytes_in_range :
    programBytes.all (fun byte => decide (byte < 256)) = true := by decide

theorem site_window (site : Site) :
    (programBytes.drop (siteOffset site)).take (siteLength site) = sitePrefix site := by
  cases site <;> decide

theorem site_bounds (site : Site) :
    1 ≤ siteLength site ∧ siteLength site ≤ 6 ∧
    siteOffset site + siteLength site ≤ programBytes.length := by
  cases site <;> decide

-- Each prefix is checked against the actual layered decoder for arbitrary trailing bytes.
theorem site_decode (site : Site) (suffix : List Nat) :
    ArchitectureCore.decode (sitePrefix site ++ suffix) =
      some (siteInstruction site, siteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem program_window_decode (site : Site) (suffix : List Nat) :
    ArchitectureCore.decode
      ((programBytes.drop (siteOffset site)).take (siteLength site) ++ suffix) =
      some (siteInstruction site, siteLength site) := by
  rw [site_window]
  exact site_decode site suffix

-- INC/DEC retain CF and control flags; other arithmetic flags follow the actual data action.
theorem inc_sp_controls (st : State) :
    (incWordData st .sp).flags.carry = st.flags.carry ∧
    (incWordData st .sp).flags.direction = st.flags.direction ∧
    (incWordData st .sp).flags.interrupt = st.flags.interrupt ∧
    (incWordData st .sp).flags.trap = st.flags.trap :=
  incWordData_control st .sp

theorem dec_sp_controls (st : State) :
    (decWordData st .sp).flags.carry = st.flags.carry ∧
    (decWordData st .sp).flags.direction = st.flags.direction ∧
    (decWordData st .sp).flags.interrupt = st.flags.interrupt ∧
    (decWordData st .sp).flags.trap = st.flags.trap :=
  decWordData_control st .sp

end SectorLisp.X86.FirmwareKeyboardProgramDraft

#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.body_length
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.program_length
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.program_bytes_in_range
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.site_window
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.site_bounds
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.site_decode
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.program_window_decode
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.inc_sp_controls
#print axioms SectorLisp.X86.FirmwareKeyboardProgramDraft.dec_sp_controls
