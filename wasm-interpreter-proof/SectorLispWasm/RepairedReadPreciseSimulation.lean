import SectorLispWasm.RepairedReadSimulation
import SectorLispWasm.RepairedReadPreciseListConsPrefix
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.ReadInternMemory
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Exact-cost actual-state, representation, source-capacity and host premises; unused input remains intact.
Only source output sizes bound heap/name capacity; no future machine state is supplied. -/
structure PreciseReaderInputs (env : ReadRuntime) (bounds : ScanBounds)
    (st out : AssemblyReader.ReaderState) (cost : Nat) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)) : Prop where
  state : ReadRuntimeState env st.eval.data.next fuel st.finish steps (BitVec.ofNat 32 st.eval.cache.toNat)
    (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) s m
  representation : ReaderMemory env st dynamic m
  scanMemory : ScanMemory bounds m
  limits : ReadLimits env bounds
  heapSpace : out.eval.data.next≤env.heapLimit
  atomSpace : out.finish≤env.atomLimit
  queueBound : st.eval.world.keys.length≤bounds.maxToken
  enough : cost≤fuel
  instanceEq : caller.inst=env.inst
  input : ScanInput w st.eval.world.keys
  valid : ∀ key∈st.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127
  noMutations : w.mutations=[]
  outputRoom : w.output.length+(st.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144
  eventRoom : w.events.length+(st.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288

def PreciseReadObjectSimulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (token : List X86.Byte) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)),
    PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
    TokenStored m bounds.scratch token → NoNul token → token.length≤bounds.maxToken →
    ReaderResult env bounds b st out value events cost
      [const32 (BitVec.ofNat 32 token.length),.basic (.call 29)] s caller m w fuel steps

def PreciseReadListSimulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)), PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
    ReaderResult env bounds b st out value events cost [.basic (.call 30)] s caller m w fuel steps

/-- Source growth derives the common scan layout at the actual caller entry. -/
theorem PreciseReaderInputs.scanLayout {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {cost : Nat} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32} {dynamic : List (Nat × List X86.Byte)}
    (inputs : PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    {events : List X86.BiosEvent} {consumed : Nat}
    (effects : ReadSourceEffects browserReaderContext st out events consumed) :
    st.finish≤bounds.scratch ∧ 32768+4*env.builtins.length≤bounds.scratch ∧
      ∀ index, index<st.eval.data.next → cellAddress index+8≤bounds.scratch := by
  have heap:=Nat.le_trans effects.heap inputs.heapSpace
  have frontier:=Nat.le_trans effects.frontier inputs.atomSpace
  have atomLayout:=inputs.limits.atomLayout
  have heapLayout:=inputs.limits.heapLayout
  refine ⟨Nat.le_trans frontier atomLayout,?_,?_⟩
  · rw [env.builtinCount]; unfold cellAddress at heapLayout; omega
  · intro index before; unfold cellAddress at heapLayout ⊢; omega

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.scanLayout
