import SectorLispWasm.EmitByte

namespace SectorLisp.WasmBridge
open Wasm

/-- Original hit branch, selected by the actual equality test in the enclosing body. -/
theorem emit_character_hit (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs) :
    ∃ acts, BrowserRun b acts
      ⟨s,f,toEList (if byte=13 then IoBody.crHit else IoBody.ordinaryHit),w⟩
      ⟨s,f,[],hitWorld w (if byte=13 then 38 else 39)⟩ := by
  obtain ⟨acts,run⟩ := browser_hit_call b s f w env.hitAddress (if byte=13 then 38 else 39)
    (by rw [instanceEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure)
  refine ⟨acts,?_⟩
  by_cases cr : byte=13 <;>
    simpa only [cr,ite_true,ite_false,IoBody.crHit,IoBody.ordinaryHit,toEList,List.map_cons,List.map_nil,const32,hitWorld] using run

/-- Complete actual character output body: hit38/39, native byte output and optional native LF output.
This normal-response corollary retains the original store and excludes configured test mutations. -/
theorem emit_character_body_correct (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 byte)) (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes byte).length ≤ 262144)
    (eventRoom : w.events.length+(characterBytes byte).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList IoBody.emitCharacter,w⟩
      ⟨s,f,[],characterWorld w byte⟩ := by
  let h := hitWorld w (if byte=13 then 38 else 39)
  let w1 := emittedWorld h byte
  let branch := if byte=13 then IoBody.crHit else IoBody.ordinaryHit
  let rest := toEList ([.getLocal 0,.call 23] ++ IoBody.lfCheck)
  have chooseHit : ReduceTrans (s,f,toEList IoBody.hitCheck)
      (s,f,[.basic (.block (.result none) branch)]) := by
    simpa only [IoBody.hitCheck,IoBody.crTest,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,branch] using local_eq_if s f 0 byte 13 IoBody.crHit IoBody.ordinaryHit saved
  obtain ⟨selectActs,selectRun,_⟩ := browser_run_of_reduceTrans (reduceTrans_append chooseHit rest) b w
  obtain ⟨hitActs,hit⟩ := emit_character_hit env b s f w byte instanceEq funcs
  have hitRest := browser_run_append (browser_void_block hit) rest
  have start : BrowserRun b (selectActs ++ ([.internal] ++ hitActs ++ [.internal]))
      ⟨s,f,toEList IoBody.emitCharacter,w⟩ ⟨s,f,rest,h⟩ := by
    have path := browser_run_trans selectRun hitRest
    simpa only [appendBrowserConfig,IoBody.emitCharacter,rest,toEList,List.map_append,List.append_assoc,
      List.nil_append,branch,h] using path
  have read : ReduceTuple (s,f,rest)
      (s,f,[const32 byte,.basic (.call 23)] ++ toEList IoBody.lfCheck) := by
    exact reduce_append (Reduce.getLocal (s := s) saved) ([.basic (.call 23)] ++ toEList IoBody.lfCheck)
  have positive : 1 ≤ (characterBytes byte).length := by
    unfold characterBytes; split <;> simp
  have firstOutput : h.output.length < 262144 := by dsimp [h,hitWorld]; omega
  have firstEvent : h.events.length < 524288 := by dsimp [h,hitWorld]; omega
  have noMutationH : h.mutations = [] := noMutations
  obtain ⟨byteActs,byteRun⟩ := emit_byte_no_mutations env b s f h byte instanceEq funcs firstOutput firstEvent noMutationH
  have first : BrowserRun b ((selectActs ++ ([.internal] ++ hitActs ++ [.internal]) ++ [.internal]) ++ byteActs)
      ⟨s,f,toEList IoBody.emitCharacter,w⟩ ⟨s,f,toEList IoBody.lfCheck,w1⟩ := by
    have path := browser_run_trans (BrowserRun.tail start (.internal read))
      (browser_run_append byteRun (toEList IoBody.lfCheck))
    simpa only [appendBrowserConfig,List.nil_append,w1] using path
  have chooseLf : ReduceTrans (s,f,toEList IoBody.lfCheck)
      (s,f,[.basic (.block (.result none) (if byte=13 then IoBody.lf else []))]) := by
    simpa only [IoBody.lfCheck,IoBody.crTest,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using local_eq_if s f 0 byte 13 IoBody.lf [] saved
  obtain ⟨lfSelectActs,lfSelect,_⟩ := browser_run_of_reduceTrans chooseLf b w1
  have tail : ∃ acts, BrowserRun b acts
      ⟨s,f,toEList (if byte=13 then IoBody.lf else []),w1⟩
      ⟨s,f,[],if byte=13 then emittedWorld w1 10 else w1⟩ := by
    by_cases cr : byte=13
    · have bytes : (characterBytes byte).length = 2 := by simp [characterBytes,cr]
      have output1 : w1.output.length < 262144 := by
        dsimp [w1,emittedWorld,h,hitWorld]; simp only [List.length_append,List.length_cons,List.length_nil]
        rw [bytes] at outputRoom; omega
      have event1 : w1.events.length < 524288 := by
        dsimp [w1,emittedWorld,h,hitWorld]; simp only [List.length_append,List.length_cons,List.length_nil]
        rw [bytes] at eventRoom; omega
      obtain ⟨acts,run⟩ := emit_byte_no_mutations env b s f w1 10 instanceEq funcs output1 event1 noMutations
      exact ⟨acts,by simpa only [cr,ite_true,IoBody.lf,toEList,List.map_cons,List.map_nil,const32] using run⟩
    · exact ⟨[],by simpa only [cr,ite_false,toEList,List.map_nil] using (BrowserRun.refl (b := b) (⟨s,f,[],w1⟩ : BrowserConfig))⟩
  obtain ⟨lfActs,lfRun⟩ := tail
  have finished := browser_run_trans first (browser_run_trans lfSelect (browser_void_block lfRun))
  have sameWorld : (if byte=13 then emittedWorld w1 10 else w1) = characterWorld w byte := by
    by_cases cr : byte=13 <;>
      simp only [w1,h,emittedWorld,characterWorld,characterBytes,cr,ite_true,ite_false,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,by simpa only [sameWorld] using finished⟩

/-- Complete original native character call/body/return with exact CR/LF output and ordered events. -/
theorem emit_character_correct (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+(characterBytes byte).length ≤ 262144)
    (eventRoom : w.events.length+(characterBytes byte).length ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 byte,.basic (.call 24)],w⟩
      ⟨s,caller,[],characterWorld w byte⟩ := by
  let entry : Frame := {inst := env.inst,locs := [.int32 byte]}
  obtain ⟨acts,body⟩ := emit_character_body_correct env b s entry w byte rfl funcs (by simp [entry])
    noMutations outputRoom eventRoom
  have called := browser_call_native_execution b s s w (characterWorld w byte) caller entry env.inst 24
    env.emitCharacterAddress [.i32] [] [] IoBody.emitCharacter [.int32 byte] [] acts
    (by rw [instanceEq]; exact env.emitCharacterBinding) (by rw [funcs]; exact env.emitCharacterClosure) rfl rfl body
  exact ⟨_,by simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.emit_character_hit
#print axioms SectorLisp.WasmBridge.emit_character_body_correct
#print axioms SectorLisp.WasmBridge.emit_character_correct
