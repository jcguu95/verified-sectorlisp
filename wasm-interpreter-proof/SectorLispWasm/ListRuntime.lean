import SectorLispWasm.ObjectAtom
import SectorLispWasm.FieldRefinement

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete original list35 and field/decoder closures share the proved output/name runtime. -/
structure ListRuntime extends ObjectRuntime where
  listAddress : Nat
  decodeAddress : Nat
  addrAddress : Nat
  carAddress : Nat
  cdrAddress : Nat
  countTemplate : Global
  listBinding : inst.funcs[35]? = some listAddress
  listClosure : funcs[listAddress]? = some
    (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32] PrintBody.list)
  decodeBinding : inst.funcs[8]? = some decodeAddress
  decodeClosure : funcs[decodeAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [] FieldBody.decode)
  addrBinding : inst.funcs[9]? = some addrAddress
  addrClosure : funcs[addrAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.addr)
  carBinding : inst.funcs[10]? = some carAddress
  carClosure : funcs[carAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.car)
  cdrBinding : inst.funcs[11]? = some cdrAddress
  cdrClosure : funcs[cdrAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32] FieldBody.cdr)
  countBinding : inst.globs[1]? = some 1

def ListRuntime.toFieldRuntime (env : ListRuntime) : FieldRuntime :=
  {inst := env.inst,funcs := env.funcs,decodeAddress := env.decodeAddress,requireAddress := env.requireAddress,
   addrAddress := env.addrAddress,countAddress := 1,decodeBinding := env.decodeBinding,decodeClosure := env.decodeClosure,
   requireBinding := env.requireBinding,requireClosure := env.requireClosure,addrBinding := env.addrBinding,
   addrClosure := env.addrClosure,countBinding := env.countBinding,carAddress := env.carAddress,cdrAddress := env.cdrAddress,
   carBinding := env.carBinding,cdrBinding := env.cdrBinding,carClosure := env.carClosure,cdrClosure := env.cdrClosure,
   memoryBinding := env.memoryBinding}

/-- Actual counter/count/memory state for recursive PRINT; no execution assumption. -/
structure ListRuntimeState (env : ListRuntime) (count fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    : Prop extends PrintRuntimeState env.toPrintRuntime fuel steps s m where
  countLookup : s.globals[1]? = some {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)}
  countFits : count < 4294967296

/-- The existing real tick also retains the actual count global used by every field call. -/
theorem ListRuntimeState.afterTick {env : ListRuntime} {count fuel : Nat} {steps : I32} {s : StoreRecord} {m : Memory}
    (state : ListRuntimeState env count fuel steps s m) (positive : 0 < fuel) :
    ListRuntimeState env count (fuel-1) (steps+1) (printTickStore env.toPrintRuntime s fuel steps) m := by
  refine ⟨state.toPrintRuntimeState.afterTick positive,?_,state.countFits⟩
  rw [print_tick_count]
  exact state.countLookup

/-- Proven PRINT name execution preserves count1 as well as its exact fuel/steps/memory state. -/
theorem list_name_correct (env : ListRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (count fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : ListRuntimeState env count fuel steps s m)
    (instEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enough : name.length+1 ≤ fuel)
    (noMutations : w.mutations = [])
    (outRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 33)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],nameWorld w name⟩ ∧
      ListRuntimeState env count (fuel-(name.length+1)) (steps+BitVec.ofNat 32 (name.length+1)) s' m := by
  obtain ⟨acts,s',run,finalState,countEq,frame⟩ := name_correct_frame env.toPrintRuntime b s caller m fuel steps offset
    registers name w state.toPrintRuntimeState instEq stored nonzero atom capacity enough noMutations outRoom eventRoom
  exact ⟨acts,s',run,finalState,countEq.trans state.countLookup,state.countFits⟩

/-- Complete actual atom object path, retaining all three state counters for list recursion. -/
theorem list_atom_correct (env : ListRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (count fuel : Nat) (steps : I32) (offset : Nat) (registers : AssemblyPrinter.PrintRegisters)
    (name : List X86.Byte) (w : HostWorld) (state : ListRuntimeState env count fuel steps s m)
    (instEq : caller.inst = env.inst) (stored : NameStored m offset name)
    (nonzero : ∀ byte ∈ name, byte ≠ 0) (atom : offset+name.length < 32768)
    (capacity : offset+name.length+1 ≤ lengthMem m) (enough : name.length+2 ≤ fuel)
    (noMutations : w.mutations = [])
    (outRoom : w.output.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 262144)
    (eventRoom : w.events.length+(AssemblyPrinter.nameRequests browserPrintContext name).length ≤ 524288) :
    ∃ acts s', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset),const32 (registerWord registers),.basic (.call 34)],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.nameRegisters name registers))],nameWorld (hitWorld w 34) name⟩ ∧
      ListRuntimeState env count (fuel-(name.length+2)) (steps+BitVec.ofNat 32 (name.length+2)) s' m ∧ PrintStoreFrame s s' := by
  obtain ⟨acts,s',run,finalState,countEq,frame⟩ := object_atom_correct_frame env.toObjectRuntime b s caller m fuel steps offset
    registers name w state.toPrintRuntimeState instEq stored nonzero atom capacity enough noMutations outRoom eventRoom
  exact ⟨acts,s',run,⟨finalState,countEq.trans state.countLookup,state.countFits⟩,frame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ListRuntimeState.afterTick
#print axioms SectorLisp.WasmBridge.list_name_correct
#print axioms SectorLisp.WasmBridge.list_atom_correct
