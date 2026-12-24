import SectorLispWasm.EmitCharacter
import SectorLisp.AssemblyPrint

namespace SectorLisp.WasmBridge
open Wasm

def extendedByte (byte : X86.Byte) : I32 := BitVec.ofNat 32 byte.toNat
def browserPrintContext : AssemblyPrinter.PrintContext := ⟨0,2⟩
def projectedRequest (r : X86.TeletypeRequest) : HostEvent :=
  .teletype (extendedByte r.character) (extendedByte r.page) (extendedByte r.color)

/-- Byte extension is injective; the 32-bit encoding cannot invent a different character. -/
theorem extended_byte_injective (a b : X86.Byte) (same : extendedByte a = extendedByte b) : a=b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := by have bound := a.isLt; omega
  have hb : b.toNat < 4294967296 := by have bound := b.isLt; omega
  have equal := congrArg BitVec.toNat same
  simpa only [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using equal

theorem extended_byte_cr (byte : X86.Byte) :
    (extendedByte byte = (13 : I32)) ↔ byte = (13 : X86.Byte) := by
  constructor
  · intro same
    exact extended_byte_injective byte 13 same
  · intro same; subst byte; rfl

/-- Actual CR/LF output bytes equal the existing original printer's character requests. -/
theorem character_request_bytes (byte : X86.Byte) :
    characterBytes (extendedByte byte) =
      (AssemblyPrinter.characterRequests browserPrintContext byte).map (fun r => extendedByte r.character) := by
  unfold characterBytes AssemblyPrinter.characterRequests
  by_cases cr : byte=BitVec.ofNat 8 13
  · have word : extendedByte byte = (13 : I32) := (extended_byte_cr byte).2 cr
    simp only [word,cr,ite_true,List.map_cons,List.map_nil]
    rfl
  · have word : extendedByte byte ≠ (13 : I32) := fun h => cr ((extended_byte_cr byte).1 h)
    simp only [word,cr,ite_false,List.map_cons,List.map_nil]

/-- The fixed browser page/color are explicit in the original request projection. -/
theorem character_request_events (byte : X86.Byte) :
    (characterBytes (extendedByte byte)).map (fun x => HostEvent.teletype x 0 2) =
      (AssemblyPrinter.characterRequests browserPrintContext byte).map projectedRequest := by
  unfold characterBytes AssemblyPrinter.characterRequests
  by_cases cr : byte=BitVec.ofNat 8 13
  · have word : extendedByte byte = (13 : I32) := (extended_byte_cr byte).2 cr
    simp only [word,cr,ite_true,List.map_cons,List.map_nil,projectedRequest,browserPrintContext]
    rfl
  · have word : extendedByte byte ≠ (13 : I32) := fun h => cr ((extended_byte_cr byte).1 h)
    simp only [word,cr,ite_false,List.map_cons,List.map_nil,projectedRequest,browserPrintContext]
    rfl

/-- Actual full native character execution implements the original PRINT character specification.
The source specification fixes requests, rather than assuming browser glyph rendering. -/
theorem emit_character_refines (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : X86.Byte)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext byte).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext byte).length ≤ 524288) :
    ∃ acts, ∃ w', BrowserRun b acts ⟨s,caller,[const32 (extendedByte byte),.basic (.call 24)],w⟩
      ⟨s,caller,[],w'⟩ ∧
      w'.output = w.output ++
        (AssemblyPrinter.characterRequests browserPrintContext byte).map (fun r => extendedByte r.character) ∧
      w'.events = w.events ++
        (AssemblyPrinter.characterRequests browserPrintContext byte).map projectedRequest ∧
      w'.keys = w.keys ∧ w'.position = w.position ∧ w'.mutations = w.mutations := by
  have length : (characterBytes (extendedByte byte)).length =
      (AssemblyPrinter.characterRequests browserPrintContext byte).length := by
    rw [character_request_bytes,List.length_map]
  obtain ⟨acts,run⟩ := emit_character_correct env b s caller w (extendedByte byte) instanceEq funcs noMutations
    (by rw [length]; exact outputRoom) (by rw [length]; exact eventRoom)
  refine ⟨acts,characterWorld w (extendedByte byte),run,?_,?_,rfl,rfl,rfl⟩
  · exact congrArg (w.output ++ ·) (character_request_bytes byte)
  · exact congrArg (w.events ++ ·) (character_request_events byte)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.extended_byte_injective
#print axioms SectorLisp.WasmBridge.extended_byte_cr
#print axioms SectorLisp.WasmBridge.character_request_bytes
#print axioms SectorLisp.WasmBridge.character_request_events
#print axioms SectorLisp.WasmBridge.emit_character_refines
