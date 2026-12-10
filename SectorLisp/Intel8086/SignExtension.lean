import SectorLisp.Intel8086.Arithmetic

namespace SectorLisp.Intel8086.SignExtension

/-- Intel1979 printed2-38: CBW extends AL's sign throughout AH; CWD extends
AX's sign throughout DX. Neither instruction modifies any flags. These are
register-only actions, with IP advancement left to the machine layer. -/
def cbwData (st : ArchitecturalState) : ArchitecturalState :=
  let value := SectorLisp.X86.readByteReg st .al
  let extended : Word := BitVec.ofNat 16
    (if value.toNat < 128 then value.toNat else value.toNat + 65280)
  SectorLisp.X86.setReg st .ax extended

def cwdData (st : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.setReg st .dx
    (if (st.regs .ax).toNat < 32768 then 0 else 65535)

theorem cbwData_frame (st : ArchitecturalState) :
    (cbwData st).memory = st.memory ∧ (cbwData st).segments = st.segments ∧
    (cbwData st).ip = st.ip ∧ (cbwData st).flags = st.flags := ⟨rfl,rfl,rfl,rfl⟩

theorem cwdData_frame (st : ArchitecturalState) :
    (cwdData st).memory = st.memory ∧ (cwdData st).segments = st.segments ∧
    (cwdData st).ip = st.ip ∧ (cwdData st).flags = st.flags := ⟨rfl,rfl,rfl,rfl⟩

end SectorLisp.Intel8086.SignExtension

#print axioms SectorLisp.Intel8086.SignExtension.cbwData_frame
#print axioms SectorLisp.Intel8086.SignExtension.cwdData_frame
