import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadObjectAtom
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The existing source reader's ordered names, frontier and independent cons heap
are represented in the actual Wasm linear memory. No evaluator or machine run is assumed. -/
structure ReaderMemory (env : ReadRuntime) (st : AssemblyReader.ReaderState)
    (dynamic : List (Nat × List X86.Byte)) (m : Memory) : Prop where
  records : st.records=InitialBuiltins.originalRecords++dynamic
  memory : ReadMemory env st.eval.data.heap st.eval.data.next st.finish dynamic m

/-- Actual object29 refines EVERY non-opening derivation of the existing source ReadObject.
The source derivation determines the result; the native atomic proof constructs its full run.
Source heap, ordered records, frontier, cache and pending are retained in the final representation. -/
theorem read_object_atom_refines (env : ReadRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (st out : AssemblyReader.ReaderState) (value : Ptr)
    (events : List X86.BiosEvent) (fuel scratch : Nat) (steps : I32)
    (token : List X86.Byte) (dynamic : List (Nat × List X86.Byte))
    (source : AssemblyReader.ReadObject browserReaderContext token st out value events)
    (opening : token≠[BitVec.ofNat 8 40])
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch) s m)
    (memory : ReaderMemory env st dynamic m)
    (stored : TokenStored m scratch token) (nonzero : NoNul token)
    (tokenBound : token.length<32768) (sourceFits : scratch+token.length<4294967296)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (newRoom : X86.firstInitialName token st.records=none →
      st.finish+token.length+1≤env.atomLimit ∧ st.finish+token.length+1≤32768 ∧ st.finish+token.length+1≤scratch) :
    ∃ actions dynamicResult,
      BrowserRun b actions
        ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 29)],w⟩
        ⟨readObjectAtomStore env s m fuel st.finish steps (BitVec.ofNat 32 st.eval.cache.toNat) token dynamic,
          caller,[const32 (runtimeWord value)],internResultWorld (hitWorld w 28) token st.records⟩ ∧
      ReadRuntimeState env out.eval.data.next (fuel-1) out.finish (steps+1)
        (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 scratch)
        (readObjectAtomStore env s m fuel st.finish steps (BitVec.ofNat 32 st.eval.cache.toNat) token dynamic)
        (internResultMemory m token st.records st.finish) ∧
      ReaderMemory env out dynamicResult (internResultMemory m token st.records st.finish) ∧ events=[] := by
  obtain ⟨same,result,trace⟩:=AssemblyReader.read_object_atom_exact opening source
  have nonempty : token≠[] := by
    cases source with
    | atom different nonempty => exact nonempty
    | list parsed => exact False.elim (opening rfl)
  obtain ⟨actions,dynamicResult,run,state',records',memory'⟩:=read_object_atom_correct env b s caller m w
    st.eval.data.next fuel st.finish scratch steps (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending)
    token dynamic st.eval.data.heap state memory.memory stored nonzero nonempty opening tokenBound sourceFits
    positive instanceEq (by simpa only [memory.records] using newRoom)
  have cache : (BitVec.ofNat 16 (token.length+1)).toNat=token.length+1 := by
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨actions,dynamicResult,?_,?_,?_,trace⟩
  · simpa only [result,memory.records] using run
  · rw [same]
    dsimp only [AssemblyReader.internState]
    rw [cache]
    simpa only [memory.records,BitVec.ofNat_add,BitVec.ofNat_eq_ofNat] using state'
  · refine ⟨?_,?_⟩
    · simpa only [same,AssemblyReader.internState,memory.records] using records'
    · simpa only [same,AssemblyReader.internState,memory.records] using memory'

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_object_atom_refines
