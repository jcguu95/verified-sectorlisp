import SectorLispWasm.PutExecution

namespace SectorLisp.WasmBridge
open Wasm

/-- AX occupies the low word, DX the high word of the original Wasm printer argument. -/
def registerWord (registers : AssemblyPrinter.PrintRegisters) : I32 :=
  registers.ax.setWidth 32 ||| (registers.dx.setWidth 32 <<< 16)

/-- Extracting the packed high word retains exactly DX and discards AX. -/
theorem register_shift (registers : AssemblyPrinter.PrintRegisters) :
    registerWord registers >>> 16 = registers.dx.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases low : i < 16
  · have within : 16+i < 32 := by omega
    have above : ¬ 16+i < 16 := by omega
    have index : 16+i-16 = i := by omega
    simp only [registerWord,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft]
    simp [within,above,index,low]
  · have outside : ¬ 16+i < 32 := by omega
    have above : ¬ 16+i < 16 := by omega
    simp only [registerWord,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft]
    simp [outside,above,low,BitVec.getLsbD_of_ge registers.dx i (by omega)]

/-- The BIOS function byte plus an 8-bit character fits the source return word. -/
theorem extended_character_word (byte : X86.Byte) :
    (BitVec.ofNat 16 (3584+byte.toNat)).setWidth 32 = (3584 : I32)+extendedByte byte := by
  apply BitVec.eq_of_toNat_eq
  have bound := byte.isLt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_add,extendedByte]
  change ((3584+byte.toNat)%65536)%4294967296 = (3584+byte.toNat%4294967296)%4294967296
  omega

/-- The actual add/shift/or result realizes the original PutChar register exchange. -/
theorem put_registers_refine (registers : AssemblyPrinter.PrintRegisters) (byte : X86.Byte) :
    putWord (registerWord registers) (extendedByte byte) =
      registerWord (AssemblyPrinter.putCharacter registers byte) := by
  unfold putWord
  rw [register_shift]
  by_cases cr : byte=BitVec.ofNat 8 13
  · have word : extendedByte byte = (13 : I32) := (extended_byte_cr byte).2 cr
    simp only [normalizedCharacter,word,ite_true,AssemblyPrinter.putCharacter,cr,registerWord]
    rfl
  · have word : extendedByte byte ≠ (13 : I32) := fun h => cr ((extended_byte_cr byte).1 h)
    simp only [normalizedCharacter,word,ite_false,AssemblyPrinter.putCharacter,cr,registerWord]
    rw [extended_character_word]

/-- Full actual native put execution refines both original registers and ordered character requests. -/
theorem put_refines (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (registers : AssemblyPrinter.PrintRegisters) (byte : X86.Byte)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext byte).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext byte).length ≤ 524288) :
    ∃ acts, ∃ w', BrowserRun b acts
      ⟨s,caller,[const32 (registerWord registers),const32 (extendedByte byte),.basic (.call 32)],w⟩
      ⟨s,caller,[const32 (registerWord (AssemblyPrinter.putCharacter registers byte))],w'⟩ ∧
      w'.output = w.output ++
        (AssemblyPrinter.characterRequests browserPrintContext byte).map (fun r => extendedByte r.character) ∧
      w'.events = w.events ++
        (AssemblyPrinter.characterRequests browserPrintContext byte).map projectedRequest ∧
      w'.keys = w.keys ∧ w'.position = w.position ∧ w'.mutations = w.mutations := by
  have length : (characterBytes (extendedByte byte)).length =
      (AssemblyPrinter.characterRequests browserPrintContext byte).length := by
    rw [character_request_bytes,List.length_map]
  obtain ⟨acts,run⟩ := put_correct env b s caller w (registerWord registers) (extendedByte byte)
    instanceEq funcs noMutations (by rw [length]; exact outputRoom) (by rw [length]; exact eventRoom)
  rw [put_registers_refine] at run
  refine ⟨acts,characterWorld w (extendedByte byte),run,?_,?_,rfl,rfl,rfl⟩
  · exact congrArg (w.output ++ ·) (character_request_bytes byte)
  · exact congrArg (w.events ++ ·) (character_request_events byte)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.register_shift
#print axioms SectorLisp.WasmBridge.extended_character_word
#print axioms SectorLisp.WasmBridge.put_registers_refine
#print axioms SectorLisp.WasmBridge.put_refines
