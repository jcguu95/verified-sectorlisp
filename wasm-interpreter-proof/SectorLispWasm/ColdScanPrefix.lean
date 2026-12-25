import SectorLispWasm.ColdScanPrepare
import SectorLispWasm.ScanPrepare

namespace SectorLisp.WasmBridge.ColdScanner
open Wasm

def scanNextStore (env : ScanRuntime) (s : StoreRecord) (m : Memory) (fuel scratch : Nat) (steps cache : I32)
    (pending : X86.Byte) (token : List X86.Byte) (key : X86.BiosKey) : StoreRecord :=
  scanReadStore env.toReadKeyRuntime
    (scanPreparedStore (scanTickStore env s fuel steps) m scratch token pending)
    {env.cacheTemplate with val := .int32 cache} {env.pendingTemplate with val := .int32 (extendedByte pending)}
    8 (extendedByte key.ascii)
def scanNextFrame (env : ScanRuntime) (token : List X86.Byte) (pending : X86.Byte) (key : X86.BiosKey) : Frame :=
  scanReadFrame (scanPreparedFrame env token pending) (extendedByte key.ascii)

/-- One full native scan26 prefix, covering both append branches and the actual key25 call,
prepares every recursive machine/memory/token duty. No subsequent execution is an assumption. -/
theorem scan_iteration_prefix (env : ScanRuntime) (bounds : ScanBounds) (b : HostBindings)
    (s : StoreRecord) (caller : Frame) (m : Memory) (count fuel : Nat) (steps cache : I32)
    (pending : X86.Byte) (token : List X86.Byte) (key : X86.BiosKey) (w : HostWorld)
    (state : ScanRuntimeState env count fuel steps cache (extendedByte pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ScanMemory bounds m) (stored : TokenStored m bounds.scratch token) (fits : token.length≤bounds.maxToken)
    (instEq : caller.inst=env.inst) (positive : 0<fuel)
    (found : w.keys[w.position]?=some (extendedByte key.ascii)) (scan : key.scan=0) (ascii : key.ascii.toNat≤127)
    (noMutations : w.mutations=[])
    (outRoom : w.output.length+(AssemblyReader.keyRequests browserReaderContext key).length≤262144)
    (eventRoom : w.events.length+(AssemblyReader.keyEvents browserReaderContext key).length≤524288) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 26)],w⟩
      ⟨scanNextStore env s m fuel bounds.scratch steps cache pending token key,caller,
        [.local 1 (scanNextFrame env token pending key) [.label 1 [] (toEList scanTerminalRest)]],readKeyWorld w (extendedByte key.ascii)⟩ ∧
    ScanRuntimeState env count (fuel-1) (steps+1) (BitVec.ofNat 32 key.word.toNat)
      (extendedByte (X86.normalizeEchoByte key.ascii)) (BitVec.ofNat 32 bounds.scratch)
      (scanNextStore env s m fuel bounds.scratch steps cache pending token key)
      (scanPreparedMemory m bounds.scratch token pending) ∧
    ScanMemory bounds (scanPreparedMemory m bounds.scratch token pending) ∧
    TokenStored (scanPreparedMemory m bounds.scratch token pending) bounds.scratch (X86.appendTokenByte pending token) ∧
    (scanNextFrame env token pending key).locs[0]?=some (.int32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length)) ∧
    (scanNextFrame env token pending key).locs[1]?=some (.int32 (extendedByte pending)) ∧
    (scanNextFrame env token pending key).locs[2]?=some (.int32 (extendedByte (X86.normalizeEchoByte key.ascii))) ∧
    (scanNextFrame env token pending key).inst=env.inst ∧
    ScanEffects w (readKeyWorld w (extendedByte key.ascii)) [key] := by
  let s1:=scanTickStore env s fuel steps
  let f1:=scanPendingFrame env (BitVec.ofNat 32 token.length) (extendedByte pending)
  let s2:=scanPreparedStore s1 m bounds.scratch token pending
  let f2:=scanPreparedFrame env token pending
  obtain ⟨entered,state1⟩:=state.nativeEntry positive caller instEq (BitVec.ofNat 32 token.length)
  obtain ⟨entryActs,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  obtain ⟨appendRun,state2,memory2,stored2,length2,old2,locals2,inst2⟩:=
    scan_append_prepared env bounds s1 m count (fuel-1) (steps+1) cache pending token state1 memory stored fits
  have appendWrapped:=reduceTrans_native_context
    (reduceTrans_append appendRun (toEList (scanReadCode++scanTerminalRest))) caller 1
  have appendPath : ReduceTrans
      (s1,caller,[.local 1 f1 [.label 1 [] (toEList scanAfterEntry)]])
      (s2,caller,[.local 1 f2 [.label 1 [] (toEList (scanReadCode++scanTerminalRest))]]) := by
    simpa only [scanAfterEntry,scanReadCode,scanTerminalRest,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.nil_append,s1,s2,f1,f2] using appendWrapped
  obtain ⟨appendActs,appendBrowser,_⟩:=browser_run_of_reduceTrans appendPath b w
  have cacheLookup : s2.globals[env.cacheAddress]?=some {env.cacheTemplate with val := .int32 cache} := by
    rw [env.cacheIndex]; exact state2.cacheLookup
  have outputLength : (characterBytes (extendedByte key.ascii)).length=
      (AssemblyReader.keyRequests browserReaderContext key).length := by rw [read_key_request_bytes,List.length_map]
  obtain ⟨readActs,readRun⟩:=scan_read_phase env.toReadKeyRuntime b s2 f2 w (extendedByte key.ascii)
    {env.cacheTemplate with val := .int32 cache} {env.pendingTemplate with val := .int32 (extendedByte pending)} 8
    inst2 state2.funcs cacheLookup env.pendingBinding state2.pendingLookup
    (by rw [env.cacheIndex]; decide) (by rw [locals2]; decide) found (by rw [scanner_byte_nat]; exact ascii)
    noMutations (by rw [outputLength]; exact outRoom)
    (by rw [outputLength]; simp only [AssemblyReader.keyEvents,List.length_cons,List.length_map] at eventRoom; omega)
  have nestedRead:=browser_run_native
    (browser_run_label (browser_run_append readRun (toEList scanTerminalRest)) 1 []) caller 1
  have readPath : BrowserRun b readActs
      ⟨s2,caller,[.local 1 f2 [.label 1 [] (toEList (scanReadCode++scanTerminalRest))]],w⟩
      ⟨scanNextStore env s m fuel bounds.scratch steps cache pending token key,caller,
        [.local 1 (scanNextFrame env token pending key) [.label 1 [] (toEList scanTerminalRest)]],readKeyWorld w (extendedByte key.ascii)⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,toEList,List.map_append,List.nil_append,
      scanNextStore,scanNextFrame,s2,s1,f2] using nestedRead
  have state3:=state2.afterRead (key:=extendedByte key.ascii)
  refine ⟨entryActs++appendActs++readActs,?_,?_,memory2,stored2,?_,?_,?_,inst2,ScanEffects.key w key scan⟩
  · exact browser_run_trans (browser_run_trans entryRun appendBrowser) readPath
  · simpa only [read_key_cache_word key scan,read_key_normalized_byte,scanNextStore,s1,s2] using state3
  · rw [show (scanNextFrame env token pending key).locs[0]?=f2.locs[0]? from setLocalFrame_other f2 2 0 _ (by decide)]
    exact length2
  · rw [show (scanNextFrame env token pending key).locs[1]?=f2.locs[1]? from setLocalFrame_other f2 2 1 _ (by decide)]
    exact old2
  · rw [←read_key_normalized_byte]
    exact List.getElem?_set_self (by rw [locals2]; decide)

end SectorLisp.WasmBridge.ColdScanner
#print axioms SectorLisp.WasmBridge.ColdScanner.scan_iteration_prefix
