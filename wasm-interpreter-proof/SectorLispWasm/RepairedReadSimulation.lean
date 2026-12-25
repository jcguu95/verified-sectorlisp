import SectorLispWasm.RepairedReadListConsPrefix
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.ReadInternMemory
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- One finite physical layout for all reader children, with no execution assumption. -/
structure ReadLimits (env : ReadRuntime) (bounds : ScanBounds) : Prop where
  tokenSpace : bounds.maxToken<32768
  heapLayout : cellAddress env.heapLimit≤bounds.scratch
  atomLimit : env.atomLimit≤32768
  atomLayout : env.atomLimit≤bounds.scratch

/-- Uniform actual-state, representation, source-capacity and host premises.
Only source output sizes bound heap/name capacity; no future machine state is supplied. -/
structure ReaderInputs (env : ReadRuntime) (bounds : ScanBounds)
    (st out : AssemblyReader.ReaderState) (cost : Nat) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)) : Prop where
  state : ReadRuntimeState env st.eval.data.next fuel st.finish steps (BitVec.ofNat 32 st.eval.cache.toNat)
    (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) s m
  representation : ReaderMemory env st dynamic m
  scanMemory : ScanMemory bounds m
  scratchCapacity : bounds.scratch≤lengthMem m
  limits : ReadLimits env bounds
  heapSpace : out.eval.data.next≤env.heapLimit
  atomSpace : out.finish≤env.atomLimit
  queueBound : st.eval.world.keys.length≤bounds.maxToken
  enough : st.eval.world.keys.length+cost≤fuel
  instanceEq : caller.inst=env.inst
  input : ScanInput w st.eval.world.keys
  valid : ∀ key∈st.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127
  noMutations : w.mutations=[]
  outputRoom : w.output.length+(st.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144
  eventRoom : w.events.length+(st.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288

/-- Complete actual reader postcondition with exact source result/state and finite tick cost. -/
def ReaderResult (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (code : List AdministrativeInstruction) (s : StoreRecord) (caller : Frame) (m : Memory)
    (w : HostWorld) (fuel : Nat) (steps : I32) : Prop :=
  ∃ actions s' m' w' dynamic' consumed,
    BrowserRun b actions ⟨s,caller,code,w⟩ ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
    ReadRuntimeState env out.eval.data.next (fuel-cost) out.finish (steps+BitVec.ofNat 32 cost)
      (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) s' m' ∧
    ReaderMemory env out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
    ReadSourceEffects browserReaderContext st out events consumed ∧
    ScanEffects w w' (st.eval.world.keys.take consumed) ∧ ScanInput w' out.eval.world.keys ∧ ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish

def ReadObjectSimulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (token : List X86.Byte) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)),
    ReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
    TokenStored m bounds.scratch token → NoNul token → token.length≤bounds.maxToken →
    ReaderResult env bounds b st out value events cost
      [const32 (BitVec.ofNat 32 token.length),.basic (.call 29)] s caller m w fuel steps

def ReadListSimulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)), ReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
    ReaderResult env bounds b st out value events cost [.basic (.call 30)] s caller m w fuel steps

/-- Source growth derives the common scan layout at the actual caller entry. -/
theorem ReaderInputs.scanLayout {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {cost : Nat} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32} {dynamic : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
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
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderInputs.scanLayout
