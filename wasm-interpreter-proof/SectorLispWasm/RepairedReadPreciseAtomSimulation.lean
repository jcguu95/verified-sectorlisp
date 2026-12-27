import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseSimulation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The atomic source rule supplies the full shared finite-resource simulation.
Actual object29 entry/comparison/intern/caller return, reader state, heap/name/page representation
and ordered input/output observations are all proved; no child execution premise is supplied. -/
theorem read_precise_atom_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (token : List X86.Byte)
    (opening : token≠[BitVec.ofNat 8 40]) (nonempty : token≠[]) :
    PreciseReadObjectSimulation env bounds b token st (AssemblyReader.internState st token)
      (.atom (X86.internName token st.records st.finish).symbol) [] 1 := by
  intro s caller m w fuel steps dynamic inputs stored nonzero tokenFits
  have newRoom : X86.firstInitialName token st.records=none →
      st.finish+token.length+1≤env.atomLimit ∧ st.finish+token.length+1≤32768 ∧
      st.finish+token.length+1≤bounds.scratch := by
    intro miss
    have capacity:=inputs.atomSpace
    change (X86.internName token st.records st.finish).finish≤env.atomLimit at capacity
    simp only [X86.internName,miss] at capacity
    exact ⟨capacity,Nat.le_trans capacity inputs.limits.atomLimit,Nat.le_trans capacity inputs.limits.atomLayout⟩
  have physicalRoom : X86.firstInitialName token st.records=none →
      st.finish+token.length+1≤lengthMem m := by
    intro miss; have cap:=inputs.representation.memory.atomMemory
    have name:=(newRoom miss).2.1; omega
  have tokenBound : token.length<32768 := by have bound:=inputs.limits.tokenSpace; omega
  have sourceFits : bounds.scratch+token.length<4294967296 := by have bound:=bounds.addressBound; omega
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have source : AssemblyReader.ReadObject browserReaderContext token st
      (AssemblyReader.internState st token) (.atom (X86.internName token st.records st.finish).symbol) [] :=
    .atom opening nonempty
  obtain ⟨actions,dynamic',run,state',memory',trace⟩:=read_object_atom_refines env b s caller m w st
    (AssemblyReader.internState st token) (.atom (X86.internName token st.records st.finish).symbol) []
    fuel bounds.scratch steps token dynamic source opening inputs.state inputs.representation
    stored nonzero tokenBound sourceFits positive inputs.instanceEq newRoom
  let m':=internResultMemory m token st.records st.finish
  let w':=internResultWorld (hitWorld w 28) token st.records
  have memoryBound:=internResultMemory_length m token st.records st.finish physicalRoom
  have effects:=read_intern_effects w token st.records
  refine ⟨actions,_,m',w',dynamic',0,run,?_,memory',
    inputs.scanMemory.afterIntern token st.records st.finish physicalRoom,?_,
    ReadSourceEffects.intern browserReaderContext st token,?_,?_,reader_atom_frame env s m fuel st.finish steps (BitVec.ofNat 32 st.eval.cache.toNat) token dynamic,intern_result_memory_preserves m token st.records st.finish physicalRoom⟩
  · simpa only [BitVec.ofNat_eq_ofNat] using state'
  · exact Nat.le_of_eq memoryBound.symm
  · simpa only [List.take_zero] using effects
  · simpa only [AssemblyReader.internState,List.drop_zero] using
      inputs.input.afterEffects (consumed:=0) (by simpa only [List.take_zero] using effects) (Nat.zero_le _)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_atom_simulation
