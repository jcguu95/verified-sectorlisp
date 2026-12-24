import SectorLispWasm.ListHead

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def properAtomWorld (w : HostWorld) (marker : X86.Byte) (name : List X86.Byte) : HostWorld :=
  characterWorld (hitWorld (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) name) 35)
    (extendedByte 41)

/-- Entire native list35 for a proper cell with an atom head, including real fields,
head/name recursion, NIL tests, closing output and native caller return. -/
theorem list_proper_atom_correct (env : ListRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (heap : Heap) (index count fuel offset : Nat) (steps : I32)
    (registers : AssemblyPrinter.PrintRegisters) (marker : X86.Byte) (name : List X86.Byte) (w : HostWorld)
    (state : ListRuntimeState env count fuel steps s m) (instEq : caller.inst = env.inst)
    (storedHeap : HeapStored heap count (memoryView m.data))
    (found : heap index = some (.atom offset,.atom 0)) (allocated : index < count)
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
      ListRuntimeState env count (fuel-(name.length+3)) (steps+BitVec.ofNat 32 (name.length+3)) s' m := by
  let entry : Frame := {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 (extendedByte marker),
    .int32 (registerWord registers),.int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0),.int32 (BitVec.ofNat 32 0)]}
  let ready := listFields entry (.atom offset) (.atom 0)
  let middle := AssemblyPrinter.nameRegisters name (AssemblyPrinter.putCharacter registers marker)
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  let w1 := nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) name
  let suffix := toEList (listConsCheck ++ listNilCheck ++ listDotted)
  have positive : 0 < fuel := by omega
  have state1 : ListRuntimeState env count (fuel-1) (steps+1) s1 m := state.afterTick positive
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (list_native_prefix env s caller m heap index count fuel steps (extendedByte marker) (registerWord registers)
      (.atom offset) (.atom 0) state instEq positive storedHeap found allocated bound fits cellCapacity) b w
  obtain ⟨headActs,s',head,finalState⟩ := list_head_atom env b s1 ready m count (fuel-1) (steps+1) offset
    registers marker name w state1 rfl
    (by simp [ready,listFields,setLocalFrame,entry,runtimeWord,SlispCompiler.pointerWord])
    (by simp [ready,listFields,setLocalFrame,entry])
    (by simp [ready,listFields,setLocalFrame,entry])
    (by simp [ready,listFields,setLocalFrame,entry]) stored nonzero atom nameCapacity (by omega) noMutations
    (by omega) (by omega)
  let ready' := setLocalFrame ready 5 (.int32 (registerWord middle))
  have wrapped := browser_run_native (browser_run_label (browser_run_append head suffix) 1 []) caller 1
  have wrapped' : BrowserRun b headActs
      ⟨s1,caller,[.local 1 ready [.label 1 [] (toEList listAfterFields)]],w⟩
      ⟨s',caller,[.local 1 ready' [.label 1 [] suffix]],w1⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,list_after_fields_exact,toEList,
      List.map_append,List.append_assoc,List.nil_append,ready',middle,w1,suffix] using wrapped
  have outTail : w1.output.length+1 ≤ 262144 := by
    obtain ⟨out,_,_⟩ := name_world_observations (hitWorld (characterWorld w (extendedByte marker)) 34) name
    change (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) name).output.length+1 ≤ 262144
    rw [out]
    simpa only [List.length_append,List.length_map,hitWorld,characterWorld,character_request_bytes] using outRoom
  have eventTail : w1.events.length+1 ≤ 524288 := by
    obtain ⟨_,events,_⟩ := name_world_observations (hitWorld (characterWorld w (extendedByte marker)) 34) name
    change (nameWorld (hitWorld (characterWorld w (extendedByte marker)) 34) name).events.length+1 ≤ 524288
    rw [events]
    simpa only [List.length_append,List.length_map,hitWorld,characterWorld,character_request_events] using eventRoom
  obtain ⟨tailActs,tail⟩ := list_nil_suffix env.toPutRuntime b s' caller ready' w1 middle rfl finalState.funcs
    (by simp [ready',ready,listFields,setLocalFrame,entry,runtimeWord,SlispCompiler.pointerWord])
    (by simp [ready',setLocalFrame,ready,listFields,entry]) (by
      have h := (name_world_observations (hitWorld (characterWorld w (extendedByte marker)) 34) name).2.2.2.2
      exact h.trans noMutations) outTail eventTail
  have path := browser_run_trans (browser_run_trans pre wrapped') tail
  have fuelEq : fuel-1-(name.length+2) = fuel-(name.length+3) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 (name.length+2) = steps+BitVec.ofNat 32 (name.length+3) := by
    simpa only [Nat.add_assoc] using name_steps_add steps (name.length+2)
  rw [fuelEq,stepsEq] at finalState
  refine ⟨preActs ++ headActs ++ tailActs,s',?_,finalState⟩
  simpa only [entry,ready,s1,ready',suffix,middle,w1,properAtomWorld] using path

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_proper_atom_correct
