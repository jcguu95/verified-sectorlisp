import SectorLispWasm.PrintInvariant

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def objectPrintCode (p : Ptr) (registers : AssemblyPrinter.PrintRegisters) : List AdministrativeInstruction :=
  [const32 (runtimeWord p),const32 (registerWord registers),.basic (.call 34)]

def listPrintCode (index : Nat) (marker : X86.Byte) (registers : AssemblyPrinter.PrintRegisters) : List AdministrativeInstruction :=
  [const32 (runtimeWord (.cell index)),const32 (extendedByte marker),const32 (registerWord registers),.basic (.call 35)]

/-- Uniform finite-resource machine simulation, quantified over real states/callers/worlds.
The finite cost is constructed from source derivations, not assumed machine behavior. -/
def PrintSimulation (env : ListRuntime) (b : HostBindings) (count : Nat) (m : Memory)
    (code : List AdministrativeInstruction) (out : AssemblyPrinter.PrintRegisters)
    (requests : List X86.TeletypeRequest) (cost : Nat) : Prop :=
  0 < cost ∧ ∀ (fuel : Nat) (steps : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld),
    ListRuntimeState env count fuel steps s m → caller.inst = env.inst → cost ≤ fuel → w.mutations = [] →
    w.output.length+requests.length ≤ 262144 → w.events.length+requests.length ≤ 524288 →
    ∃ acts s' w', BrowserRun b acts ⟨s,caller,code,w⟩ ⟨s',caller,[const32 (registerWord out)],w'⟩ ∧
      ListRuntimeState env count (fuel-cost) (steps+BitVec.ofNat 32 cost) s' m ∧ PrintEffects w w' requests ∧ PrintStoreFrame s s'

theorem PrintMemory.list_allocated {semantic : AssemblyLisp.EvalState} {names : X86.SymbolNames} {m : Memory}
    (memory : PrintMemory semantic names m) {index : Nat} {marker : X86.Byte}
    {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest}
    (source : AssemblyPrinter.PrintList browserPrintContext semantic names index marker registers out requests) :
    index < semantic.data.next := by
  cases source with
  | proper found _ => exact memory.allocated index _ _ found
  | cons found _ _ => exact memory.allocated index _ _ found
  | dotted found _ _ _ => exact memory.allocated index _ _ found

/-- The original atom rule supplies the full uniform simulation from actual native object34. -/
theorem print_atom_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (offset : Nat) (registers : AssemblyPrinter.PrintRegisters) (name : List X86.Byte)
    (lookup : names offset = some name) (nonzero : ∀ byte ∈ name, byte ≠ 0) :
    PrintSimulation env b semantic.data.next m (objectPrintCode (.atom offset) registers)
      (AssemblyPrinter.nameRegisters name registers) (AssemblyPrinter.nameRequests browserPrintContext name)
      (name.length+2) := by
  refine ⟨by omega,?_⟩
  intro fuel steps s caller w state instEq enough noMutations outRoom eventRoom
  obtain ⟨acts,s',run,finalState,frame⟩ := list_atom_correct env b s caller m semantic.data.next fuel steps offset
    registers name w state instEq (memory.nameStored offset name lookup) nonzero
    (memory.nameBound offset name lookup) (memory.nameCapacity offset name lookup) enough noMutations outRoom eventRoom
  have effects := (PrintEffects.hit w 34).trans (PrintEffects.name (hitWorld w 34) name)
  refine ⟨acts,s',nameWorld (hitWorld w 34) name,?_,finalState,?_,frame⟩
  · simpa only [objectPrintCode,runtimeWord,SlispCompiler.pointerWord] using run
  · simpa only [List.nil_append] using effects

/-- A proved list simulation supplies the real child of the original object cell path. -/
theorem print_object_cell_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index : Nat) (registers out : AssemblyPrinter.PrintRegisters) (requests : List X86.TeletypeRequest)
    (cost : Nat) (allocated : index < semantic.data.next)
    (child : PrintSimulation env b semantic.data.next m (listPrintCode index 40 registers) out requests cost) :
    PrintSimulation env b semantic.data.next m (objectPrintCode (.cell index) registers) out requests (cost+1) := by
  refine ⟨by omega,?_⟩
  intro fuel steps s caller w state instEq enough noMutations outRoom eventRoom
  let entry : Frame := {inst := env.inst,locs := [.int32 (runtimeWord (.cell index)),.int32 (registerWord registers)]}
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  have positive : 0 < fuel := by omega
  obtain ⟨childActs,s',w',run,finalState,effects,frame⟩ := child.2 (fuel-1) (steps+1) s1 entry w
    (state.afterTick positive) rfl (by omega) noMutations outRoom eventRoom
  have run' : BrowserRun b childActs
      ⟨s1,entry,[const32 (runtimeWord (.cell index)),const32 40,const32 (registerWord registers),.basic (.call 35)],w⟩
      ⟨s',entry,[const32 (registerWord out)],w'⟩ := by
    simpa only [listPrintCode,extendedByte,BitVec.ofNat_eq_ofNat,BitVec.toNat_ofNat,Nat.reduceMod] using run
  obtain ⟨acts,path⟩ := object_cell_composition env.toObjectRuntime b s s' caller m fuel steps
    (runtimeWord (.cell index)) (registerWord registers) (registerWord out) w w' childActs state.toPrintRuntimeState
    instEq positive (copy_cell_tag index (memory.encoded index allocated)) run'
  have fuelEq : fuel-1-cost = fuel-(cost+1) := by omega
  have stepsEq := name_steps_add steps cost
  rw [fuelEq,stepsEq] at finalState
  exact ⟨acts,s',w',path,finalState,effects,(PrintStoreFrame.tick env.toPrintRuntime s fuel steps).trans frame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.PrintMemory.list_allocated
#print axioms SectorLisp.WasmBridge.print_atom_simulation
#print axioms SectorLisp.WasmBridge.print_object_cell_simulation
