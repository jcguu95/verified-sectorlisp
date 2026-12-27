import SectorLispWasm.RepairedReadListConsPrefix
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseListPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Full actual list30 entry/scanner/save/non-close test, reaching the exact cons continuation.
The prefix is constructed without any child execution hypothesis and retains all source observations. -/
theorem read_precise_list_cons_prefix (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (source : X86.scanToken st.pending [] st.eval.world.keys=some result)
    (closing : result.token≠[BitVec.ofNat 8 41]) (lengthFits : result.token.length<4294967296)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ReaderMemory env st dynamic m) (scanMemory : ScanMemory bounds m)
    (budget : st.eval.world.keys.length≤bounds.maxToken) (enough : result.consumed+1≤fuel)
    (instanceEq : caller.inst=env.inst) (input : ScanInput w st.eval.world.keys)
    (valid : ∀ key∈st.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127) (noMutations : w.mutations=[])
    (outRoom : w.output.length+(st.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : w.events.length+(st.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288)
    (frontier : st.finish≤bounds.scratch) (table : 32768+4*env.builtins.length≤bounds.scratch)
    (heapBelow : ∀ index, index<st.eval.data.next → SlispCompiler.Wasm.cellAddress index+8≤bounds.scratch) :
    ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[.basic (.call 30)],w⟩
        ⟨s',caller,[.local 1 (readScannedListFrame env (BitVec.ofNat 32 result.token.length))
          [.label 1 [] (toEList ReadBody.listCons)]],w'⟩ ∧
      ReadRuntimeState env (AssemblyReader.scanState browserReaderContext st result).eval.data.next
        (fuel-1-result.consumed) (AssemblyReader.scanState browserReaderContext st result).finish
        (steps+1+BitVec.ofNat 32 result.consumed)
        (BitVec.ofNat 32 (AssemblyReader.scanState browserReaderContext st result).eval.cache.toNat)
        (extendedByte (AssemblyReader.scanState browserReaderContext st result).pending)
        (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      ReaderMemory env (AssemblyReader.scanState browserReaderContext st result) dynamic m' ∧
      ScanMemory bounds m' ∧ TokenStored m' bounds.scratch result.token ∧ NoNul result.token ∧
      ScanInput w' (AssemblyReader.scanState browserReaderContext st result).eval.world.keys ∧
      w'.position=w.position+result.consumed ∧
      w'.output=w.output++(AssemblyReader.scanRequests browserReaderContext st result).map (fun r=>extendedByte r.character) ∧
      w'.events=w.events++(AssemblyReader.scanEvents browserReaderContext st result).map projectedReaderEvent ∧
      w'.mutations=w.mutations ∧ lengthMem m≤lengthMem m' ∧ ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  obtain ⟨prefixActions,s',m',w',prefixRun,state',memory',scanMemory',stored,nonzero,input',position,output,events,mutations,growth,globalsFrame,bytesFrame⟩:=
    read_precise_list_scan_prefix env bounds b st result source s caller m w fuel steps dynamic state memory scanMemory
      budget enough instanceEq input valid noMutations outRoom eventRoom frontier table heapBelow
  let f:=readScannedListFrame env (BitVec.ofNat 32 result.token.length)
  have saved : f.locs[0]?=some (.int32 (BitVec.ofNat 32 result.token.length)) := by
    simpa only [f,readScannedListFrame,setLocalFrame] using
      List.getElem?_set_self (l:=(readListFrame env).locs) (i:=0)
        (a:=.int32 (BitVec.ofNat 32 result.token.length)) (by simp [readListFrame])
  have selection:=read_list_cons_selection s' f env.inst m' bounds.scratch result.token
    (state'.internContext memory'.memory.atomMemory) rfl stored (by have h:=X86.scan_token_nonempty source; intro empty; rw [empty] at h; simp at h)
    lengthFits (by have h:=bounds.addressBound; omega) saved closing
  obtain ⟨selectionActions,selected,_⟩:=browser_run_of_reduceTrans
    (reduceTrans_native_context selection caller 1) b w'
  have full:=browser_run_trans prefixRun selected
  refine ⟨prefixActions++selectionActions,s',m',w',?_,state',memory',scanMemory',stored,nonzero,
    input',position,output,events,mutations,growth,globalsFrame,bytesFrame⟩
  simpa only [f] using full

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_list_cons_prefix
