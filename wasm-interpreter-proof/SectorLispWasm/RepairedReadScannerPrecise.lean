import SectorLispWasm.ColdScanPreciseRefinement
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadObjectRefinement
import SectorLispWasm.ScanNames
import SectorLispWasm.RepairedReadFrame
import SectorLispWasm.ReadAtomicFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- A complete actual scan26 from a represented original reader state.
The independent successful scanToken supplies its semantic result; scan_correct constructs
all native recursion and proves the global, name, heap and capacity frames used below. -/
theorem read_scan_precise_refines (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (source : X86.scanToken st.pending [] st.eval.world.keys=some result)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ReaderMemory env st dynamic m) (scanMemory : ScanMemory bounds m)
    (budget : st.eval.world.keys.length≤bounds.maxToken) (enough : result.consumed≤fuel)
    (instanceEq : caller.inst=env.inst) (input : ScanInput w st.eval.world.keys)
    (valid : ∀ key∈st.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127) (noMutations : w.mutations=[])
    (outRoom : w.output.length+(st.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : w.events.length+(st.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288)
    (frontier : st.finish≤bounds.scratch) (table : 32768+4*env.builtins.length≤bounds.scratch)
    (heapBelow : ∀ index, index<st.eval.data.next → SlispCompiler.Wasm.cellAddress index+8≤bounds.scratch) :
    ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[const32 0,.basic (.call 26)],w⟩
        ⟨s',caller,[const32 (BitVec.ofNat 32 result.token.length)],w'⟩ ∧
      ReadRuntimeState env (AssemblyReader.scanState browserReaderContext st result).eval.data.next
        (fuel-result.consumed) (AssemblyReader.scanState browserReaderContext st result).finish
        (steps+BitVec.ofNat 32 result.consumed)
        (BitVec.ofNat 32 (AssemblyReader.scanState browserReaderContext st result).eval.cache.toNat)
        (extendedByte (AssemblyReader.scanState browserReaderContext st result).pending)
        (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      ReaderMemory env (AssemblyReader.scanState browserReaderContext st result) dynamic m' ∧
      ScanMemory bounds m' ∧ TokenStored m' bounds.scratch result.token ∧ NoNul result.token ∧
      ScanInput w' (AssemblyReader.scanState browserReaderContext st result).eval.world.keys ∧
      w'.position=w.position+result.consumed ∧
      w'.output=w.output++(AssemblyReader.scanRequests browserReaderContext st result).map (fun r=>extendedByte r.character) ∧
      w'.events=w.events++(AssemblyReader.scanEvents browserReaderContext st result).map projectedReaderEvent ∧
      w'.mutations=w.mutations ∧ lengthMem m≤lengthMem m' ∧ ScanStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  obtain ⟨actions,s',m',w',run,scanState,scanMemory',token,effects,input',position,frame,storeFrame,growth⟩:=
    ColdScanner.precise_scan_refines env.toScanRuntime bounds b st.eval.data.next st.pending [] st.eval.world.keys result source
      s caller m w fuel steps (BitVec.ofNat 32 st.eval.cache.toNat) state.toScanRuntimeState scanMemory
      (ColdScanner.TokenStored.empty m bounds.scratch)
      (by simpa only [List.length_nil,Nat.zero_add] using budget) enough instanceEq input valid noMutations outRoom eventRoom
  have state':=state.afterScan scanState storeFrame
  have memory':=memory.memory.afterScan frame growth frontier table heapBelow
  have nonzero : NoNul result.token:=scan_token_no_nul st.pending [] st.eval.world.keys result
    (by intro i bound; simp at bound) source
  refine ⟨actions,s',m',w',?_,?_,?_,scanMemory',token,nonzero,?_,position,?_,?_,effects.mutations,growth,storeFrame,frame.restrict frontier⟩
  · simpa only [List.length_nil,BitVec.ofNat_eq_ofNat] using run
  · simpa only [AssemblyReader.scanState] using state'
  · exact ⟨memory.records,memory'⟩
  · simpa only [AssemblyReader.scanState] using input'
  · exact effects.output
  · exact effects.events

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_scan_precise_refines
