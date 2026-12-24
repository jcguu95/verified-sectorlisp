import SectorLispWasm.ScanTerminal

namespace SectorLisp.WasmBridge
open Wasm

/-- Ordered observations of the original consumed BIOS-key prefix, projected to browser hosts. -/
structure ScanEffects (w w' : HostWorld) (consumed : List X86.BiosKey) : Prop where
  output : w'.output=w.output ++ (consumed.flatMap (AssemblyReader.keyRequests browserReaderContext)).map (fun r=>extendedByte r.character)
  events : w'.events=w.events ++ (consumed.flatMap (AssemblyReader.keyEvents browserReaderContext)).map projectedReaderEvent
  keys : w'.keys=w.keys
  position : w'.position=w.position+consumed.length
  mutations : w'.mutations=w.mutations

theorem ScanEffects.refl (w : HostWorld) : ScanEffects w w [] := by
  constructor <;> simp

theorem ScanEffects.hit (w : HostWorld) (rule : I32) : ScanEffects w (hitWorld w rule) [] := by
  constructor <;> simp [hitWorld]

theorem ScanEffects.key (w : HostWorld) (key : X86.BiosKey) (scan : key.scan=0) :
    ScanEffects w (readKeyWorld w (extendedByte key.ascii)) [key] := by
  obtain ⟨output,events,keys,position,mutations⟩:=read_key_world_observations w key scan
  constructor
  · simpa using output
  · simpa using events
  · exact keys
  · simpa using position
  · exact mutations

theorem ScanEffects.trans {w v z : HostWorld} {a c : List X86.BiosKey}
    (first : ScanEffects w v a) (second : ScanEffects v z c) : ScanEffects w z (a++c) := by
  refine ⟨?_,?_,second.keys.trans first.keys,?_,second.mutations.trans first.mutations⟩
  · rw [second.output,first.output,List.flatMap_append,List.map_append,List.append_assoc]
  · rw [second.events,first.events,List.flatMap_append,List.map_append,List.append_assoc]
  · rw [second.position,first.position,List.length_append,Nat.add_assoc]

theorem ScanEffects.output_length {w v : HostWorld} {keys : List X86.BiosKey} (effects : ScanEffects w v keys) :
    v.output.length=w.output.length+(keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length := by
  rw [effects.output,List.length_append,List.length_map]

theorem ScanEffects.events_length {w v : HostWorld} {keys : List X86.BiosKey} (effects : ScanEffects w v keys) :
    v.events.length=w.events.length+(keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length := by
  rw [effects.events,List.length_append,List.length_map]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanEffects.refl
#print axioms SectorLisp.WasmBridge.ScanEffects.hit
#print axioms SectorLisp.WasmBridge.ScanEffects.key
#print axioms SectorLisp.WasmBridge.ScanEffects.trans
#print axioms SectorLisp.WasmBridge.ScanEffects.output_length
#print axioms SectorLisp.WasmBridge.ScanEffects.events_length
