import SectorLispWasm.OutputRuntime

namespace SectorLisp.WasmBridge
open Wasm

/-- Exact output byte body, preserving the write-before-event order and any configured event mutations. -/
theorem emit_byte_body_correct (env : OutputRuntime) (b : HostBindings) (s s' : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 byte))
    (outputRoom : w.output.length < 262144) (eventRoom : w.events.length < 524288)
    (mutations : applyHostMutations b w.events.length w.mutations s = some s') :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList IoBody.emitByte,w⟩ ⟨s',f,[],emittedWorld w byte⟩ := by
  let rest : List AdministrativeInstruction :=
    [const32 1,.basic (.getLocal 0),const32 0,const32 2,.basic (.call 2)]
  have read : ReduceTuple (s,f,toEList IoBody.emitByte) (s,f,[const32 byte,.basic (.call 1)] ++ rest) := by
    simpa only [ReduceTuple,IoBody.emitByte,toEList,List.map_cons,List.map_nil,const32,rest,
      List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) [.basic (.call 1),const32 1,.basic (.getLocal 0),const32 0,const32 2,.basic (.call 2)]
  obtain ⟨writeActs,write⟩ := browser_write_call b s f w env.writeAddress byte
    (by rw [instanceEq]; exact env.writeBinding) (by rw [funcs]; exact env.writeClosure) outputRoom
  have writeRest : BrowserRun b writeActs
      ⟨s,f,[const32 byte,.basic (.call 1)] ++ rest,w⟩
      ⟨s,f,rest,{w with output := w.output ++ [byte]}⟩ := by
    simpa only [appendBrowserConfig,List.nil_append] using browser_run_append write rest
  have readEvent : ReduceTuple (s,f,rest) (s,f,[const32 1,const32 byte,const32 0,const32 2,.basic (.call 2)]) := by
    simpa only [ReduceTuple,rest,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal saved) [const32 1] [const32 0,const32 2,.basic (.call 2)] rfl
  obtain ⟨eventActs,event⟩ := browser_event_call b s s' f {w with output := w.output ++ [byte]}
    env.eventAddress 1 byte 0 2 (by rw [instanceEq]; exact env.eventBinding)
    (by rw [funcs]; exact env.eventClosure) mutations eventRoom
  have first : BrowserRun b [.internal] ⟨s,f,toEList IoBody.emitByte,w⟩
      ⟨s,f,[const32 byte,.basic (.call 1)] ++ rest,w⟩ := .tail (.refl _) (.internal read)
  have afterRead := BrowserRun.tail (browser_run_trans first writeRest) (.internal readEvent)
  refine ⟨[.internal] ++ writeActs ++ [.internal] ++ eventActs,?_⟩
  simpa [emittedWorld,browserEvent,show (1 : I32) ≠ 0 by decide] using browser_run_trans afterRead event

/-- Actual native emit_byte invocation/body/caller return, with exact output and ordered event. -/
theorem emit_byte_correct (env : OutputRuntime) (b : HostBindings) (s s' : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (outputRoom : w.output.length < 262144) (eventRoom : w.events.length < 524288)
    (mutations : applyHostMutations b w.events.length w.mutations s = some s') :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 byte,.basic (.call 23)],w⟩
      ⟨s',caller,[],emittedWorld w byte⟩ := by
  let entry : Frame := {inst := env.inst,locs := [.int32 byte]}
  obtain ⟨acts,body⟩ := emit_byte_body_correct env b s s' entry w byte rfl funcs (by simp [entry])
    outputRoom eventRoom mutations
  have called := browser_call_native_execution b s s' w (emittedWorld w byte) caller entry env.inst 23
    env.emitByteAddress [.i32] [] [] IoBody.emitByte [.int32 byte] [] acts
    (by rw [instanceEq]; exact env.emitByteBinding) (by rw [funcs]; exact env.emitByteClosure) rfl rfl body
  exact ⟨_,by simpa only [vToEList,const32,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using called⟩

/-- The normal unmodified host environment leaves the actual machine store unchanged. -/
theorem emit_byte_no_mutations (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst = env.inst) (funcs : s.funcs = env.funcs)
    (outputRoom : w.output.length < 262144) (eventRoom : w.events.length < 524288)
    (noMutations : w.mutations = []) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 byte,.basic (.call 23)],w⟩
      ⟨s,caller,[],emittedWorld w byte⟩ :=
  emit_byte_correct env b s s caller w byte instanceEq funcs outputRoom eventRoom (by rw [noMutations]; rfl)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.emit_byte_body_correct
#print axioms SectorLisp.WasmBridge.emit_byte_correct
#print axioms SectorLisp.WasmBridge.emit_byte_no_mutations
