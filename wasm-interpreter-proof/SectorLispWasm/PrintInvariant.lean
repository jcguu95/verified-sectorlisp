import SectorLispWasm.ListDottedComposition

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Static representation shared by every recursive PRINT child. No execution is assumed. -/
structure PrintMemory (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) : Prop where
  heap : HeapStored semantic.data.heap semantic.data.next (memoryView m.data)
  allocated : ∀ index head tail, semantic.data.heap index = some (head,tail) → index < semantic.data.next
  encoded : ∀ index, index < semantic.data.next → 32768+4*index < 4294967296
  addressFits : ∀ index, index < semantic.data.next → cellAddress index < 4294967296
  cellCapacity : ∀ index, index < semantic.data.next → cellAddress index+8 ≤ lengthMem m
  nameStored : ∀ offset name, names offset = some name → NameStored m offset name
  nameBound : ∀ offset name, names offset = some name → offset+name.length < 32768
  nameCapacity : ∀ offset name, names offset = some name → offset+name.length+1 ≤ lengthMem m

/-- Exact observable output/event projection and unchanged input/test configuration. -/
structure PrintEffects (w w' : HostWorld) (requests : List X86.TeletypeRequest) : Prop where
  output : w'.output = w.output ++ requests.map (fun r => extendedByte r.character)
  events : w'.events = w.events ++ requests.map projectedRequest
  keys : w'.keys = w.keys
  position : w'.position = w.position
  mutations : w'.mutations = w.mutations

theorem PrintEffects.refl (w : HostWorld) : PrintEffects w w [] := by
  constructor <;> simp

theorem PrintEffects.hit (w : HostWorld) (rule : I32) : PrintEffects w (hitWorld w rule) [] := by
  constructor <;> simp [hitWorld]

theorem PrintEffects.character (w : HostWorld) (byte : X86.Byte) :
    PrintEffects w (characterWorld w (extendedByte byte)) (AssemblyPrinter.characterRequests browserPrintContext byte) := by
  constructor
  · exact congrArg (w.output ++ ·) (character_request_bytes byte)
  · exact congrArg (w.events ++ ·) (character_request_events byte)
  · rfl
  · rfl
  · rfl

theorem PrintEffects.name (w : HostWorld) (name : List X86.Byte) :
    PrintEffects w (nameWorld w name) (AssemblyPrinter.nameRequests browserPrintContext name) := by
  obtain ⟨a,b,c,d,e⟩ := name_world_observations w name
  exact ⟨a,b,c,d,e⟩

theorem PrintEffects.trans {w v z : HostWorld} {a b : List X86.TeletypeRequest}
    (first : PrintEffects w v a) (second : PrintEffects v z b) : PrintEffects w z (a++b) := by
  refine ⟨?_,?_,second.keys.trans first.keys,second.position.trans first.position,second.mutations.trans first.mutations⟩
  · rw [second.output,first.output,List.map_append,List.append_assoc]
  · rw [second.events,first.events,List.map_append,List.append_assoc]

theorem PrintEffects.output_length {w v : HostWorld} {requests : List X86.TeletypeRequest}
    (effects : PrintEffects w v requests) : v.output.length = w.output.length+requests.length := by
  rw [effects.output,List.length_append,List.length_map]

theorem PrintEffects.events_length {w v : HostWorld} {requests : List X86.TeletypeRequest}
    (effects : PrintEffects w v requests) : v.events.length = w.events.length+requests.length := by
  rw [effects.events,List.length_append,List.length_map]

theorem print_steps_compose (steps : I32) (a b : Nat) :
    steps+BitVec.ofNat 32 a+BitVec.ofNat 32 b = steps+BitVec.ofNat 32 (a+b) := by
  rw [BitVec.add_assoc,BitVec.ofNat_add]

theorem print_character_41_length : (AssemblyPrinter.characterRequests browserPrintContext 41).length = 1 := by decide +kernel

theorem print_character_249_length : (AssemblyPrinter.characterRequests browserPrintContext 249).length = 1 := by decide +kernel

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.PrintEffects.refl
#print axioms SectorLisp.WasmBridge.PrintEffects.hit
#print axioms SectorLisp.WasmBridge.PrintEffects.character
#print axioms SectorLisp.WasmBridge.PrintEffects.name
#print axioms SectorLisp.WasmBridge.PrintEffects.trans
#print axioms SectorLisp.WasmBridge.PrintEffects.output_length
#print axioms SectorLisp.WasmBridge.PrintEffects.events_length
#print axioms SectorLisp.WasmBridge.print_steps_compose
#print axioms SectorLisp.WasmBridge.print_character_41_length
#print axioms SectorLisp.WasmBridge.print_character_249_length
