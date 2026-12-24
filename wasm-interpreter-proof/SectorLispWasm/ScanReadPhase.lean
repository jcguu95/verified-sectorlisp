import SectorLispWasm.ScanEntry

namespace SectorLisp.WasmBridge
open Wasm

def scanReadCode : Wasm.Expr := [.call 25,.setLocal 2,.getLocal 2,.setGlobal 8]
def scanReadFrame (f : Frame) (key : I32) : Frame := setLocalFrame f 2 (.int32 (normalizedCharacter key))
def scanReadStore (env : ReadKeyRuntime) (s : StoreRecord) (cache pending : Global)
    (pendingAddress : Nat) (key : I32) : StoreRecord :=
  writeGlobal (writeGlobal s env.cacheAddress cache (.int32 key)) pendingAddress pending (.int32 (normalizedCharacter key))

/-- Complete actual scan read phase, including native key25 and local2/global8 assignments. -/
theorem scan_read_phase (env : ReadKeyRuntime) (b : HostBindings) (s : StoreRecord) (f : Frame)
    (w : HostWorld) (key : I32) (cache pending : Global) (pendingAddress : Nat)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (cacheLookup : s.globals[env.cacheAddress]? = some cache)
    (pendingBinding : env.inst.globs[8]? = some pendingAddress)
    (pendingLookup : s.globals[pendingAddress]? = some pending)
    (different : env.cacheAddress ≠ pendingAddress) (locals : 2 < f.locs.length)
    (found : w.keys[w.position]? = some key) (ascii : key.toNat ≤ 127) (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes key).length ≤ 262144)
    (eventRoom : w.events.length+1+(characterBytes key).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList scanReadCode,w⟩
      ⟨scanReadStore env s cache pending pendingAddress key,scanReadFrame f key,[],readKeyWorld w key⟩ := by
  let s1 := writeGlobal s env.cacheAddress cache (.int32 key)
  let f1 := scanReadFrame f key
  obtain ⟨keyActs,keyRun⟩ := read_key_correct env b s f w key cache instanceEq funcs cacheLookup found ascii
    noMutations outputRoom eventRoom
  have pending1 : s1.globals[pendingAddress]? = some pending := by
    rw [global_write_other s env.cacheAddress pendingAddress cache (.int32 key) different]
    exact pendingLookup
  have save : ReduceTuple (s1,f,[const32 (normalizedCharacter key),.basic (.setLocal 2)]) (s1,f1,[]) :=
    Reduce.setLocal rfl locals rfl
  have saved : f1.locs[2]? = some (.int32 (normalizedCharacter key)) := List.getElem?_set_self locals
  have read : ReduceTuple (s1,f1,[.basic (.getLocal 2),.basic (.setGlobal 8)])
      (s1,f1,[const32 (normalizedCharacter key),.basic (.setGlobal 8)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.setGlobal 8)]
  have write : ReduceTuple (s1,f1,[const32 (normalizedCharacter key),.basic (.setGlobal 8)])
      (scanReadStore env s cache pending pendingAddress key,f1,[]) :=
    global_write_step s1 f1 8 pendingAddress pending (.int32 (normalizedCharacter key))
      (by rw [show f1.inst=env.inst from instanceEq]; exact pendingBinding) pending1
  have saveRest : ReduceTuple
      (s1,f,[const32 (normalizedCharacter key),.basic (.setLocal 2),.basic (.getLocal 2),.basic (.setGlobal 8)])
      (s1,f1,[.basic (.getLocal 2),.basic (.setGlobal 8)]) :=
    reduce_append save [.basic (.getLocal 2),.basic (.setGlobal 8)]
  have suffix : ReduceTrans
      (s1,f,[const32 (normalizedCharacter key),.basic (.setLocal 2),.basic (.getLocal 2),.basic (.setGlobal 8)])
      (scanReadStore env s cache pending pendingAddress key,f1,[]) := .tail (.tail (.tail .refl saveRest) read) write
  obtain ⟨suffixActs,suffixRun,_⟩ := browser_run_of_reduceTrans suffix b (readKeyWorld w key)
  refine ⟨keyActs ++ suffixActs,?_⟩
  simpa only [appendBrowserConfig,scanReadCode,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,s1,f1] using
    browser_run_trans (browser_run_append keyRun (toEList [.setLocal 2,.getLocal 2,.setGlobal 8])) suffixRun

/-- The two distinct globals retain raw key versus normalized pending; all other state is framed. -/
theorem scanReadStore_observations (env : ReadKeyRuntime) (s : StoreRecord) (cache pending : Global)
    (pendingAddress : Nat) (key : I32)
    (cacheLookup : s.globals[env.cacheAddress]? = some cache)
    (pendingLookup : s.globals[pendingAddress]? = some pending) (different : env.cacheAddress ≠ pendingAddress) :
    (scanReadStore env s cache pending pendingAddress key).globals[env.cacheAddress]? = some {cache with val := .int32 key} ∧
    (scanReadStore env s cache pending pendingAddress key).globals[pendingAddress]? =
      some {pending with val := .int32 (normalizedCharacter key)} ∧
    (∀ index, env.cacheAddress ≠ index → pendingAddress ≠ index →
      (scanReadStore env s cache pending pendingAddress key).globals[index]? = s.globals[index]?) ∧
    (scanReadStore env s cache pending pendingAddress key).mems = s.mems ∧
    (scanReadStore env s cache pending pendingAddress key).funcs = s.funcs ∧
    (scanReadStore env s cache pending pendingAddress key).tables = s.tables := by
  have pending1 : (writeGlobal s env.cacheAddress cache (.int32 key)).globals[pendingAddress]? = some pending := by
    rw [global_write_other s env.cacheAddress pendingAddress cache (.int32 key) different]; exact pendingLookup
  refine ⟨?_,global_write_lookup _ _ _ _ pending1,?_,rfl,rfl,rfl⟩
  · unfold scanReadStore
    rw [global_write_other _ pendingAddress env.cacheAddress pending (.int32 (normalizedCharacter key)) different.symm]
    exact global_write_lookup _ _ _ _ cacheLookup
  · intro index cacheDifferent pendingDifferent
    unfold scanReadStore
    rw [global_write_other _ pendingAddress index pending (.int32 (normalizedCharacter key)) pendingDifferent,
      global_write_other s env.cacheAddress index cache (.int32 key) cacheDifferent]

theorem scanReadFrame_observations (f : Frame) (key : I32) (locals : 2 < f.locs.length) :
    (scanReadFrame f key).locs[2]? = some (.int32 (normalizedCharacter key)) ∧
    (∀ index, 2 ≠ index → (scanReadFrame f key).locs[index]? = f.locs[index]?) ∧
    (scanReadFrame f key).inst = f.inst := by
  exact ⟨List.getElem?_set_self locals,fun index different => setLocalFrame_other _ _ _ _ different,rfl⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_read_phase
#print axioms SectorLisp.WasmBridge.scanReadStore_observations
#print axioms SectorLisp.WasmBridge.scanReadFrame_observations
