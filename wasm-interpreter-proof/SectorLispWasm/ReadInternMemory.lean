import SectorLispWasm.ReadCostProperties

namespace SectorLisp.WasmBridge
open Wasm

theorem internCopyMemory_type (m : Memory) (finish : Nat) (token : List X86.Byte) :
    (internCopyMemory m finish token).type=m.type := by
  induction token generalizing m finish with
  | nil => rfl
  | cons byte token ih =>
    change (internCopyMemory (byteMemory m finish byte) (finish+1) token).type=m.type
    rw [ih]; rfl

theorem internCreatedMemory_type (m : Memory) (finish : Nat) (token : List X86.Byte) :
    (internCreatedMemory m finish token).type=m.type := by
  change (internCopyMemory m finish token).type=m.type
  exact internCopyMemory_type m finish token

/-- Intern creates names inside existing atom memory; it retains the reader's finite page budget. -/
theorem ScanMemory.afterIntern {bounds : ScanBounds} {m : Memory} (memory : ScanMemory bounds m)
    (token : List X86.Byte) (records : List (Nat × List X86.Byte)) (finish : Nat)
    (room : X86.firstInitialName token records=none → finish+token.length+1≤lengthMem m) :
    ScanMemory bounds (internResultMemory m token records finish) := by
  cases lookup : X86.firstInitialName token records with
  | some symbol => simpa only [internResultMemory,lookup] using memory
  | none =>
    simp only [internResultMemory,lookup]
    have length:=internCreatedMemory_length m finish token (room lookup)
    obtain ⟨old,whole,bound⟩:=memory.pages
    refine ⟨?_,⟨old,length.trans whole,bound⟩,?_⟩
    · rw [internCreatedMemory_type]; exact memory.address
    · rw [internCreatedMemory_type]; exact memory.maximum

theorem internResultMemory_length (m : Memory) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat)
    (room : X86.firstInitialName token records=none → finish+token.length+1≤lengthMem m) :
    lengthMem (internResultMemory m token records finish)=lengthMem m := by
  cases lookup : X86.firstInitialName token records with
  | some symbol => simp only [internResultMemory,lookup]
  | none => simpa only [internResultMemory,lookup] using internCreatedMemory_length m finish token (room lookup)

/-- Native hit/intern bookkeeping does not change reader input, output or BIOS-event observations. -/
theorem read_intern_effects (w : HostWorld) (token : List X86.Byte) (records : List (Nat × List X86.Byte)) :
    ScanEffects w (internResultWorld (hitWorld w 28) token records) [] := by
  cases lookup : X86.firstInitialName token records <;>
    constructor <;> simp [internResultWorld,lookup,hitWorld]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanMemory.afterIntern
#print axioms SectorLisp.WasmBridge.internResultMemory_length
#print axioms SectorLisp.WasmBridge.read_intern_effects

#print axioms SectorLisp.WasmBridge.internCopyMemory_type
#print axioms SectorLisp.WasmBridge.internCreatedMemory_type
