import SectorLispWasm.ListProperAtom

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def properAtomRequests (marker : X86.Byte) (name : List X86.Byte) : List X86.TeletypeRequest :=
  AssemblyPrinter.characterRequests browserPrintContext marker ++
    AssemblyPrinter.nameRequests browserPrintContext name ++ AssemblyPrinter.characterRequests browserPrintContext 41

theorem proper_atom_observations (w : HostWorld) (marker : X86.Byte) (name : List X86.Byte) :
    (properAtomWorld w marker name).output = w.output ++ (properAtomRequests marker name).map (fun r => extendedByte r.character) ∧
    (properAtomWorld w marker name).events = w.events ++ (properAtomRequests marker name).map projectedRequest ∧
    (properAtomWorld w marker name).keys = w.keys ∧ (properAtomWorld w marker name).position = w.position ∧
    (properAtomWorld w marker name).mutations = w.mutations := by
  obtain ⟨out,events,keys,pos,mutation⟩ := name_world_observations (hitWorld (characterWorld w (extendedByte marker)) 34) name
  refine ⟨?_,?_,keys,pos,mutation⟩
  · change (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) name).output ++
      characterBytes (extendedByte 41) = _
    rw [out]
    simp only [characterWorld,hitWorld,properAtomRequests,character_request_bytes,List.map_append,List.append_assoc]
  · change (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) name).events ++
      (characterBytes (extendedByte 41)).map (fun x => HostEvent.teletype x 0 2) = _
    rw [events]
    simp only [characterWorld,hitWorld,properAtomRequests,character_request_events,List.map_append,List.append_assoc]

/-- Entire native proper-cell execution implements the original PrintList.proper rule and ordered requests. -/
theorem list_proper_atom_refines (env : ListRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (index count fuel offset : Nat) (steps : I32)
    (registers : AssemblyPrinter.PrintRegisters) (marker : X86.Byte) (name : List X86.Byte) (w : HostWorld)
    (state : ListRuntimeState env count fuel steps s m) (instEq : caller.inst = env.inst)
    (storedHeap : HeapStored semantic.data.heap count (memoryView m.data))
    (found : AssemblyLisp.fetch semantic (.cell index) = some (.atom offset,.atom 0))
    (nameLookup : names offset = some name) (allocated : index < count)
    (bound : 32768+4*index < 4294967296) (fits : cellAddress index < 4294967296)
    (cellCapacity : cellAddress index+8 ≤ lengthMem m)
    (stored : NameStored m offset name) (nonzero : ∀ byte ∈ name, byte ≠ 0)
    (atom : offset+name.length < 32768) (nameCapacity : offset+name.length+1 ≤ lengthMem m)
    (enough : name.length+3 ≤ fuel) (noMutations : w.mutations = [])
    (outRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length+1 ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext marker).length+
      (AssemblyPrinter.nameRequests browserPrintContext name).length+1 ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (runtimeWord (.cell index)),const32 (extendedByte marker),const32 (registerWord registers),
        .basic (.call 35)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.putCharacter
        (AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers marker)) 41))],
        properAtomWorld w marker name⟩ ∧
      ListRuntimeState env count (fuel-(name.length+3)) (steps+BitVec.ofNat 32 (name.length+3)) s' m ∧
      AssemblyPrinter.PrintList browserPrintContext semantic names index marker registers
        (AssemblyPrinter.putCharacter (AssemblyPrinter.nameRegisters name
          (AssemblyPrinter.putCharacter registers marker)) 41) (properAtomRequests marker name) ∧
      (properAtomWorld w marker name).output = w.output ++
        (properAtomRequests marker name).map (fun r => extendedByte r.character) ∧
      (properAtomWorld w marker name).events = w.events ++ (properAtomRequests marker name).map projectedRequest ∧
      (properAtomWorld w marker name).keys = w.keys ∧ (properAtomWorld w marker name).position = w.position ∧
      (properAtomWorld w marker name).mutations = w.mutations := by
  obtain ⟨acts,s',run,finalState⟩ := list_proper_atom_correct env b s caller m semantic.data.heap index count fuel offset
    steps registers marker name w state instEq storedHeap found allocated bound fits cellCapacity
    stored nonzero atom nameCapacity enough noMutations outRoom eventRoom
  have source : AssemblyPrinter.PrintList browserPrintContext semantic names index marker registers
      (AssemblyPrinter.putCharacter (AssemblyPrinter.nameRegisters name
        (AssemblyPrinter.putCharacter registers marker)) 41) (properAtomRequests marker name) :=
    AssemblyPrinter.PrintList.proper found (AssemblyPrinter.PrintObject.atom nameLookup nonzero)
  exact ⟨acts,s',run,finalState,source,proper_atom_observations w marker name⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.proper_atom_observations
#print axioms SectorLisp.WasmBridge.list_proper_atom_refines
