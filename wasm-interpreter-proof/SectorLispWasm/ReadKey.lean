import SectorLispWasm.ReadKeyControl

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete read/require/cache bindings extending the actual output runtime.
No callee execution or correctness is an assumption. -/
structure ReadKeyRuntime extends OutputRuntime where
  readAddress : Nat
  requireAddress : Nat
  readKeyAddress : Nat
  cacheAddress : Nat
  readBinding : inst.funcs[0]? = some readAddress
  requireBinding : inst.funcs[5]? = some requireAddress
  readKeyBinding : inst.funcs[25]? = some readKeyAddress
  cacheBinding : inst.globs[7]? = some cacheAddress
  readClosure : funcs[readAddress]? = some (.funcHost (.tf [] [.i32]) (.hostfuncidx 0))
  requireClosure : funcs[requireAddress]? = some
    (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  readKeyClosure : funcs[readKeyAddress]? = some
    (.funcNative inst (.tf [] [.i32]) [.i32] IoBody.readKey)

def keyFrame (f : Frame) (key : I32) : Frame := {f with locs := f.locs.set 0 (.int32 key)}
def consumedKeyWorld (w : HostWorld) : HostWorld := {w with position := w.position+1}
def keyEventWorld (w : HostWorld) (key : I32) : HostWorld :=
  {consumedKeyWorld w with events := w.events ++ [.keyboard key 0]}
def readKeyWorld (w : HostWorld) (key : I32) : HostWorld := characterWorld (keyEventWorld w key) key

/-- Complete native read_key body: consume, validate, cache, keyboard event, echo, normalize.
The unchanged store fields and caller frame follow from the real instruction path. -/
theorem read_key_body_correct (env : ReadKeyRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (key : I32) (cache : Global)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (localRoom : 0 < f.locs.length)
    (cacheLookup : s.globals[env.cacheAddress]? = some cache)
    (found : w.keys[w.position]? = some key) (ascii : key.toNat ≤ 127)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes key).length ≤ 262144)
    (eventRoom : w.events.length+1+(characterBytes key).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList IoBody.readKey,w⟩
      ⟨writeGlobal s env.cacheAddress cache (.int32 key),keyFrame f key,
        [const32 (normalizedCharacter key)],readKeyWorld w key⟩ := by
  let f1 := keyFrame f key
  let s1 := writeGlobal s env.cacheAddress cache (.int32 key)
  let w1 := consumedKeyWorld w
  let w2 := keyEventWorld w key
  have inst1 : f1.inst = env.inst := instanceEq
  have saved : f1.locs[0]? = some (.int32 key) := by
    exact List.getElem?_set_self localRoom
  have setKey : ReduceTuple (s,f,[const32 key,.basic (.setLocal 0)]) (s,f1,[]) :=
    Reduce.setLocal rfl localRoom rfl
  obtain ⟨readActs,read⟩ := browser_read_call b s f w env.readAddress key
    (by rw [instanceEq]; exact env.readBinding) (by rw [funcs]; exact env.readClosure) found
  have readSaved : BrowserRun b (readActs ++ [.internal])
      ⟨s,f,toEList [.call 0,.setLocal 0],w⟩ ⟨s,f1,[],w1⟩ := by
    simpa only [appendBrowserConfig,toEList,List.map_cons,List.map_nil,List.nil_append,
      List.cons_append,w1,consumedKeyWorld] using
      BrowserRun.tail (browser_run_append read [.basic (.setLocal 0)]) (.internal setKey)
  obtain ⟨signed,unsigned⟩ := read_key_ascii_checks key ascii
  have check7 := read_key_check_execution s f1 key 0 7 (.ge .s) env.requireAddress saved signed
    (by rw [inst1]; exact env.requireBinding) (by rw [inst1,funcs]; exact env.requireClosure)
  have check8 := read_key_check_execution s f1 key 127 8 (.le .u) env.requireAddress saved unsigned
    (by rw [inst1]; exact env.requireBinding) (by rw [inst1,funcs]; exact env.requireClosure)
  have checks : ReduceTrans
      (s,f1,toEList (readKeyCheck (.ge .s) 0 7 ++ readKeyCheck (.le .u) 127 8)) (s,f1,[]) := by
    have first := reduceTrans_append check7 (toEList (readKeyCheck (.le .u) 127 8))
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using (first.trans check8 : ReduceTrans (s,f1,toEList (readKeyCheck (.ge .s) 0 7) ++ toEList (readKeyCheck (.le .u) 127 8)) (s,f1,[]))
  have cacheRead : ReduceTuple (s,f1,toEList readKeyCache)
      (s,f1,[const32 key,.basic (.setGlobal 7)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.setGlobal 7)]
  have cacheWrite : ReduceTuple (s,f1,[const32 key,.basic (.setGlobal 7)]) (s1,f1,[]) :=
    global_write_step s f1 7 env.cacheAddress cache (.int32 key)
      (by rw [inst1]; exact env.cacheBinding) cacheLookup
  have cacheRun : ReduceTrans (s,f1,toEList readKeyCache) (s1,f1,[]) :=
    .tail (.tail .refl cacheRead) cacheWrite
  have guardPath : ReduceTrans
      (s,f1,toEList (readKeyCheck (.ge .s) 0 7 ++ readKeyCheck (.le .u) 127 8 ++ readKeyCache))
      (s1,f1,[]) := by
    have first := reduceTrans_append checks (toEList readKeyCache)
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using (first.trans cacheRun : ReduceTrans (s,f1,toEList (readKeyCheck (.ge .s) 0 7 ++ readKeyCheck (.le .u) 127 8) ++ toEList readKeyCache) (s1,f1,[]))
  obtain ⟨prefixActs,prefixRun,_⟩ := browser_run_of_reduceTrans guardPath b w1
  have beforeEvent : BrowserRun b (readActs ++ [.internal] ++ prefixActs)
      ⟨s,f,toEList (IoBody.readKey.take 16),w⟩ ⟨s1,f1,[],w1⟩ := by
    have start := browser_run_append readSaved
      (toEList (readKeyCheck (.ge .s) 0 7 ++ readKeyCheck (.le .u) 127 8 ++ readKeyCache))
    have path := browser_run_trans start prefixRun
    simpa only [appendBrowserConfig,IoBody.readKey,List.take,readKeyCheck,readKeyCache,toEList,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using path
  have eventArgs : ReduceTuple (s1,f1,toEList readKeyEvent)
      (s1,f1,[const32 0,const32 key,const32 0,const32 0,.basic (.call 2)]) :=
    reduce_context (Reduce.getLocal saved) [const32 0]
      [const32 0,const32 0,.basic (.call 2)] rfl
  have room : w1.events.length < 524288 := by dsimp [w1,consumedKeyWorld]; omega
  obtain ⟨eventActs,eventRun⟩ := browser_event_call b s1 s1 f1 w1 env.eventAddress 0 key 0 0
    (by rw [inst1]; exact env.eventBinding) (by change s.funcs[_]? = _; rw [funcs]; exact env.eventClosure)
    (by rw [show w1.mutations = [] from noMutations]; rfl) room
  have event : BrowserRun b ([.internal] ++ eventActs)
      ⟨s1,f1,toEList readKeyEvent,w1⟩ ⟨s1,f1,[],w2⟩ := by
    have path := browser_run_trans (BrowserRun.tail (BrowserRun.refl _) (.internal eventArgs)) eventRun
    simpa only [w2,keyEventWorld,w1,consumedKeyWorld,browserEvent,ite_true,List.nil_append] using path
  obtain ⟨echoActs,echoRun⟩ := emit_character_correct env.toOutputRuntime b s1 f1 w2 key inst1
    (by exact funcs) (by exact noMutations) (by exact outputRoom)
    (by dsimp [w2,keyEventWorld,consumedKeyWorld]; simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  have echoRead : ReduceTuple (s1,f1,toEList readKeyEcho)
      (s1,f1,[const32 key,.basic (.call 24)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 24)]
  have echo : BrowserRun b ([.internal] ++ echoActs)
      ⟨s1,f1,toEList readKeyEcho,w2⟩ ⟨s1,f1,[],readKeyWorld w key⟩ :=
    browser_run_trans (BrowserRun.tail (BrowserRun.refl _) (.internal echoRead)) echoRun
  obtain ⟨selectActs,selection,_⟩ := browser_run_of_reduceTrans
    (read_key_selection_execution s1 f1 key saved) b (readKeyWorld w key)
  have tail := browser_run_trans
    (browser_run_append echo (toEList readKeySelection)) selection
  have tail' := browser_run_trans
    (browser_run_append event (toEList (readKeyEcho ++ readKeySelection))) tail
  have whole := browser_run_trans
    (browser_run_append beforeEvent (toEList (readKeyEvent ++ readKeyEcho ++ readKeySelection))) tail'
  refine ⟨readActs ++ [.internal] ++ prefixActs ++ ([.internal] ++ eventActs ++ ([.internal] ++ echoActs ++ selectActs)),?_⟩
  simpa only [appendBrowserConfig,IoBody.readKey,List.take,readKeyCheck,readKeyCache,readKeyEvent,
    readKeyEcho,readKeySelection,toEList,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
    List.cons_append,List.nil_append,f1,s1] using whole

/-- Full native call25 and return to the original caller, with no assumed callee path. -/
theorem read_key_correct (env : ReadKeyRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (key : I32) (cache : Global)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (cacheLookup : s.globals[env.cacheAddress]? = some cache)
    (found : w.keys[w.position]? = some key) (ascii : key.toNat ≤ 127)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes key).length ≤ 262144)
    (eventRoom : w.events.length+1+(characterBytes key).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[.basic (.call 25)],w⟩
      ⟨writeGlobal s env.cacheAddress cache (.int32 key),caller,
        [const32 (normalizedCharacter key)],readKeyWorld w key⟩ := by
  let entry : Frame := {inst := env.inst,locs := [.int32 0]}
  obtain ⟨acts,body⟩ := read_key_body_correct env b s entry w key cache rfl funcs (by simp [entry])
    cacheLookup found ascii noMutations outputRoom eventRoom
  have called := browser_call_native_execution b s _ w _ caller (keyFrame entry key) env.inst 25
    env.readKeyAddress [] [.i32] [.i32] IoBody.readKey [] [.int32 (normalizedCharacter key)] acts
    (by rw [instanceEq]; exact env.readKeyBinding) (by rw [funcs]; exact env.readKeyClosure) rfl rfl body
  exact ⟨_,by simpa only [vToEList,List.map_cons,List.map_nil,List.nil_append,const32] using called⟩

/-- Exact cache value and preservation of every other global and store component. -/
theorem read_key_store_observations (env : ReadKeyRuntime) (s : StoreRecord) (cache : Global)
    (key : I32) (found : s.globals[env.cacheAddress]? = some cache) :
    (writeGlobal s env.cacheAddress cache (.int32 key)).globals[env.cacheAddress]? =
      some {cache with val := .int32 key} ∧
    (∀ index, env.cacheAddress ≠ index →
      (writeGlobal s env.cacheAddress cache (.int32 key)).globals[index]? = s.globals[index]?) ∧
    (writeGlobal s env.cacheAddress cache (.int32 key)).mems = s.mems ∧
    (writeGlobal s env.cacheAddress cache (.int32 key)).funcs = s.funcs ∧
    (writeGlobal s env.cacheAddress cache (.int32 key)).tables = s.tables := by
  exact ⟨global_write_lookup _ _ _ _ found,fun index different => global_write_other _ _ _ _ _ different,
    rfl,rfl,rfl⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.read_key_body_correct
#print axioms SectorLisp.WasmBridge.read_key_correct
#print axioms SectorLisp.WasmBridge.read_key_store_observations
