import SectorLisp.Intel8086.Instruction

namespace SectorLisp.Intel8086.FlagData

/-- Actual AH bits replace SF/ZF/AF/PF/CF only. OF, DF, IF and TF retain their
incoming values. Flag-word/LAHF reserved-bit policy belongs to the shared
root encoding module, not to this five-bit store operation. -/
def sahfData (st : ArchitecturalState) : ArchitecturalState :=
  let value := (SectorLisp.X86.readByteReg st .ah).toNat
  {st with flags := {st.flags with
    carry := value % 2 == 1
    parity := value / 4 % 2 == 1
    auxiliary := value / 16 % 2 == 1
    zero := value / 64 % 2 == 1
    sign := value / 128 % 2 == 1}}

/-- Seven intrinsic flag changes. Recognition delay for STI is a separate
controller request, never an assumed successful external interrupt handler.
No unsupported instruction is silently interpreted as an identity action. -/
def simpleFlagData (operation : FlagOperation) (st : ArchitecturalState) :
    Option ArchitecturalState :=
  match operation with
  | .clc => some {st with flags := {st.flags with carry := false}}
  | .cmc => some {st with flags := {st.flags with carry := !st.flags.carry}}
  | .stc => some {st with flags := {st.flags with carry := true}}
  | .cld => some {st with flags := {st.flags with direction := false}}
  | .std => some {st with flags := {st.flags with direction := true}}
  | .cli => some {st with flags := {st.flags with interrupt := false}}
  | .sti => some {st with flags := {st.flags with interrupt := true}}
  | .sahf => some (sahfData st)
  | .lahf | .pushf | .popf => none

def requestsRecognitionDelay : FlagOperation → Bool
  | .sti => true
  | _ => false

theorem sahfData_frame (st : ArchitecturalState) :
    (sahfData st).regs = st.regs ∧ (sahfData st).memory = st.memory ∧
    (sahfData st).segments = st.segments ∧ (sahfData st).ip = st.ip ∧
    (sahfData st).flags.overflow = st.flags.overflow ∧
    (sahfData st).flags.direction = st.flags.direction ∧
    (sahfData st).flags.interrupt = st.flags.interrupt ∧
    (sahfData st).flags.trap = st.flags.trap := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.Intel8086.FlagData

#print axioms SectorLisp.Intel8086.FlagData.sahfData_frame
