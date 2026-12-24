import SectorLispWasm.ScanInvariant
import SectorLispWasm.ScanFinish

namespace SectorLisp.WasmBridge
open Wasm

def scanTerminalRest : Wasm.Expr := ScanBody.spaceCheck ++ ScanBody.continueCheck ++ ScanBody.finish

def scanTerminalStore (env : ScanRuntime) (s : StoreRecord) (m : Memory) (fuel : Nat)
    (steps cache pending scratch length key : I32) : StoreRecord :=
  scanReadStore env.toReadKeyRuntime
    (scratchAppendStore (scanTickStore env s fuel steps) m scratch length pending)
    {env.cacheTemplate with val := .int32 cache} {env.pendingTemplate with val := .int32 pending} 8 key

/-- A complete terminating scan26 call: actual tick, append/ensure/store8, key25, both checks,
hit27/require9 and original caller return. Every phase context follows from one concrete invariant.
This terminal iteration is not yet the recursive scanToken correctness theorem. -/
theorem scan_terminal_correct (env : ScanRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (count fuel pages : Nat) (steps cache pending scratch length key : I32) (w : HostWorld)
    (state : ScanRuntimeState env count fuel steps cache pending scratch s m)
    (instEq : caller.inst=env.inst) (positive : 0<fuel)
    (whole : lengthMem m=pages*pageSize) (memoryType : m.type.address=.i32) (pagesFit : pages<65536)
    (nowrap : scratch.toNat+length.toNat+1+65535<4294967296)
    (capacity : max pages (ceilingPages (scratch+length+1).toNat) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (max pages (ceilingPages (scratch+length+1).toNat) ≤ ·)=true)
    (nonspace : 32<pending.toNat) (nonzero : length+1≠0)
    (stop : scanContinue pending (normalizedCharacter key)=false)
    (found : w.keys[w.position]?=some key) (ascii : key.toNat≤127) (noMutations : w.mutations=[])
    (outRoom : w.output.length+(characterBytes key).length≤262144)
    (eventRoom : w.events.length+1+(characterBytes key).length≤524288) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 length,.basic (.call 26)],w⟩
      ⟨scanTerminalStore env s m fuel steps cache pending scratch length key,caller,
        [const32 (length+1)],hitWorld (readKeyWorld w key) 27⟩ ∧
      ScanRuntimeState env count (fuel-1) (steps+1) key (normalizedCharacter key) scratch
        (scanTerminalStore env s m fuel steps cache pending scratch length key)
        (scratchAppendMemory m scratch length pending) := by
  let s1 := scanTickStore env s fuel steps
  let f1 := scanPendingFrame env length pending
  let s2 := scratchAppendStore s1 m scratch length pending
  let f2 := scanAppendedFrame env length pending
  let m2 := scratchAppendMemory m scratch length pending
  let s3 := scanTerminalStore env s m fuel steps cache pending scratch length key
  let f3 := scanReadFrame f2 key
  obtain ⟨entered,state1⟩ := state.nativeEntry positive caller instEq length
  obtain ⟨entryActs,entryRun,_⟩ := browser_run_of_reduceTrans entered b w
  have inst1 : f1.inst=env.inst := rfl
  have context := state1.appendContext f1 inst1 length pages whole memoryType pagesFit nowrap capacity maximum
  obtain ⟨localLength,localOld,appendedLength,appendedOld,appendedLocals,appendedInst⟩ := scan_frame_locals env length pending
  have appendRun := scan_append_nonspace s1 f1 m scratch length pending context
    localLength localOld (by simp [f1,scanPendingFrame,scanFrame,setLocalFrame]) nonspace
  have state2 := state1.afterAppend f1 context
  have afterAppend := reduceTrans_native_context
    (reduceTrans_append appendRun (toEList (scanReadCode ++ scanTerminalRest))) caller 1
  have appendPath : ReduceTrans
      (s1,caller,[.local 1 f1 [.label 1 [] (toEList scanAfterEntry)]])
      (s2,caller,[.local 1 f2 [.label 1 [] (toEList (scanReadCode ++ scanTerminalRest))]]) := by
    simpa only [scanAfterEntry,scanReadCode,scanTerminalRest,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.nil_append,f1,f2,s1,s2,scanAppendedFrame] using afterAppend
  obtain ⟨appendActs,appendBrowser,_⟩ := browser_run_of_reduceTrans appendPath b w
  have cacheLookup : s2.globals[env.cacheAddress]?=some {env.cacheTemplate with val := .int32 cache} := by
    rw [env.cacheIndex]; exact state2.cacheLookup
  obtain ⟨readActs,readRun⟩ := scan_read_phase env.toReadKeyRuntime b s2 f2 w key
    {env.cacheTemplate with val := .int32 cache} {env.pendingTemplate with val := .int32 pending} 8
    appendedInst state2.funcs cacheLookup env.pendingBinding state2.pendingLookup
    (by rw [env.cacheIndex]; decide) (by rw [appendedLocals]; decide) found ascii noMutations outRoom eventRoom
  have nestedRead := browser_run_native
    (browser_run_label (browser_run_append readRun (toEList scanTerminalRest)) 1 []) caller 1
  have readPath : BrowserRun b readActs
      ⟨s2,caller,[.local 1 f2 [.label 1 [] (toEList (scanReadCode ++ scanTerminalRest))]],w⟩
      ⟨s3,caller,[.local 1 f3 [.label 1 [] (toEList scanTerminalRest)]],readKeyWorld w key⟩ := by
    simpa only [nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig,toEList,List.map_append,List.nil_append,
      s3,scanTerminalStore,s2,s1,f3] using nestedRead
  have savedLength : f3.locs[0]?=some (.int32 (length+1)) := by
    rw [show f3.locs[0]?=f2.locs[0]? from setLocalFrame_other f2 2 0 _ (by decide)]
    exact appendedLength
  have savedOld : f3.locs[1]?=some (.int32 pending) := by
    rw [show f3.locs[1]?=f2.locs[1]? from setLocalFrame_other f2 2 1 _ (by decide)]
    exact appendedOld
  have savedKey : f3.locs[2]?=some (.int32 (normalizedCharacter key)) :=
    List.getElem?_set_self (by rw [appendedLocals]; decide)
  have state3 := state2.afterRead (key:=key)
  obtain ⟨finishActs,finishRun⟩ := scan_terminal_suffix env.toReadKeyRuntime b s3 caller f3 (readKeyWorld w key)
    (length+1) pending (normalizedCharacter key) appendedInst state3.funcs savedLength savedOld savedKey
    nonzero nonspace stop
  refine ⟨entryActs ++ appendActs ++ readActs ++ finishActs,?_,state3⟩
  exact browser_run_trans (browser_run_trans (browser_run_trans entryRun appendBrowser) readPath) finishRun

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_terminal_correct
