import SectorLispWasm.HostFaultContext
import SectorLispWasm.EmitCharacter

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

private theorem failed_event_call (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32) (observation : HostFaultObservation)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (fault : browserOutcome b 2 [.int32 1,.int32 byte,.int32 0,.int32 2] s w=
      some (.failed observation)) :
    BrowserFailedExecution b ⟨s,f,[const32 1,const32 byte,const32 0,const32 2,.basic (.call 2)],w⟩
      observation := by
  have core := call_host_boundary s f 2 env.eventAddress 2 [.i32,.i32,.i32,.i32] []
    [.int32 1,.int32 byte,.int32 0,.int32 2]
    (by rw [instanceEq];exact env.eventBinding) (by rw [funcs];exact env.eventClosure) rfl
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans core b w
  refine ⟨actions,⟨s,f,[.callHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)
    [.int32 1,.int32 byte,.int32 0,.int32 2]],w⟩,run,?_⟩
  exact ⟨.tf [.i32,.i32,.i32,.i32] [],2,[.int32 1,.int32 byte,.int32 0,.int32 2],
    .base [] [],to_of_val (.callHostV (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)
    [.int32 1,.int32 byte,.int32 0,.int32 2] (.base [] [])),rfl,fault⟩

/-- Full emit23 body reaches output-limit failure before its event call; the
failure observation includes the byte appended by the actual write import. -/
theorem emit_byte_output_failure_body (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 byte)) (full : 262144≤w.output.length) :
    BrowserFailedExecution b ⟨s,f,toEList IoBody.emitByte,w⟩
      ⟨s,{w with output := w.output++[byte]},.outputLimit⟩ := by
  let rest : List AdministrativeInstruction :=
    [const32 1,.basic (.getLocal 0),const32 0,const32 2,.basic (.call 2)]
  have read : ReduceTuple (s,f,toEList IoBody.emitByte)
      (s,f,[const32 byte,.basic (.call 1)]++rest) := by
    simpa only [ReduceTuple,IoBody.emitByte,toEList,List.map_cons,List.map_nil,const32,rest,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved)
      [.basic (.call 1),const32 1,.basic (.getLocal 0),const32 0,const32 2,.basic (.call 2)]
  have failed := (write_limit_failed_execution b s f env.writeAddress byte w
    (by rw [instanceEq];exact env.writeBinding) (by rw [funcs];exact env.writeClosure) full).append rest
  exact failed.before (BrowserRun.tail (.refl _) (.internal read))

private theorem emit_byte_event_failure_body (env : OutputRuntime) (b : HostBindings)
    (s : StoreRecord) (f : Frame) (w : HostWorld) (byte : I32)
    (observation : HostFaultObservation) (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 byte)) (outputRoom : w.output.length<262144)
    (fault : browserOutcome b 2 [.int32 1,.int32 byte,.int32 0,.int32 2] s
      {w with output := w.output++[byte]}=some (.failed observation)) :
    BrowserFailedExecution b ⟨s,f,toEList IoBody.emitByte,w⟩ observation := by
  let rest : List AdministrativeInstruction :=
    [const32 1,.basic (.getLocal 0),const32 0,const32 2,.basic (.call 2)]
  have read : ReduceTuple (s,f,toEList IoBody.emitByte)
      (s,f,[const32 byte,.basic (.call 1)]++rest) := by
    simpa only [ReduceTuple,IoBody.emitByte,toEList,List.map_cons,List.map_nil,const32,rest,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved)
      [.basic (.call 1),const32 1,.basic (.getLocal 0),const32 0,const32 2,.basic (.call 2)]
  obtain ⟨writeActs,write⟩ := browser_write_call b s f w env.writeAddress byte
    (by rw [instanceEq];exact env.writeBinding) (by rw [funcs];exact env.writeClosure) outputRoom
  have writeRest : BrowserRun b writeActs
      ⟨s,f,[const32 byte,.basic (.call 1)]++rest,w⟩
      ⟨s,f,rest,{w with output := w.output++[byte]}⟩ := by
    simpa only [appendBrowserConfig,List.nil_append] using browser_run_append write rest
  have readEvent : ReduceTuple (s,f,rest)
      (s,f,[const32 1,const32 byte,const32 0,const32 2,.basic (.call 2)]) := by
    simpa only [ReduceTuple,rest,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal saved) [const32 1] [const32 0,const32 2,.basic (.call 2)] rfl
  have first : BrowserRun b [.internal] ⟨s,f,toEList IoBody.emitByte,w⟩
      ⟨s,f,[const32 byte,.basic (.call 1)]++rest,w⟩ := .tail (.refl _) (.internal read)
  exact (failed_event_call env b s f {w with output := w.output++[byte]} byte observation
    instanceEq funcs fault).before (BrowserRun.tail (browser_run_trans first writeRest) (.internal readEvent))

/-- Event-limit failure occurs after the successful byte write and event append.
Both observations survive; no normal host response resumes the pending call. -/
theorem emit_byte_event_limit_failure_body (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 byte)) (outputRoom : w.output.length<262144)
    (full : 524288≤w.events.length) (noMutations : w.mutations=[]) :
    BrowserFailedExecution b ⟨s,f,toEList IoBody.emitByte,w⟩
      ⟨s,emittedWorld w byte,.eventLimit⟩ := by
  have mutations : hostMutationsOutcome b w.events.length w.mutations s=some (.normal s) := by
    rw [noMutations];rfl
  have outcome := browser_event_limit_observation b s s {w with output := w.output++[byte]}
    1 byte 0 2 full mutations
  have world : { {w with output := w.output++[byte]} with
      events := w.events++[browserEvent 1 byte 0 2]}=emittedWorld w byte := by
    simp [emittedWorld,browserEvent]
  rw [world] at outcome
  exact emit_byte_event_failure_body env b s f w byte _ instanceEq funcs saved outputRoom outcome

/-- Complete native23 output-limit failure, with its original caller suspended. -/
theorem emit_byte_output_failure (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (full : 262144≤w.output.length) :
    BrowserFailedExecution b ⟨s,caller,[const32 byte,.basic (.call 23)],w⟩
      ⟨s,{w with output := w.output++[byte]},.outputLimit⟩ := by
  have body := emit_byte_output_failure_body env b s ⟨[.int32 byte]++nZeros [],env.inst⟩ w byte
    rfl funcs rfl full
  exact call_native_failed_execution b s caller env.inst 23 env.emitByteAddress [.i32] [] []
    IoBody.emitByte [.int32 byte] w _ (by rw [instanceEq];exact env.emitByteBinding)
    (by rw [funcs];exact env.emitByteClosure) rfl body

/-- Complete native23 event-limit failure retains the earlier byte and new event. -/
theorem emit_byte_event_limit_failure (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (outputRoom : w.output.length<262144) (full : 524288≤w.events.length) (noMutations : w.mutations=[]) :
    BrowserFailedExecution b ⟨s,caller,[const32 byte,.basic (.call 23)],w⟩
      ⟨s,emittedWorld w byte,.eventLimit⟩ := by
  have body := emit_byte_event_limit_failure_body env b s ⟨[.int32 byte]++nZeros [],env.inst⟩ w byte
    rfl funcs rfl outputRoom full noMutations
  exact call_native_failed_execution b s caller env.inst 23 env.emitByteAddress [.i32] [] []
    IoBody.emitByte [.int32 byte] w _ (by rw [instanceEq];exact env.emitByteBinding)
    (by rw [funcs];exact env.emitByteClosure) rfl body

private theorem emit_character_failure_from_byte (env : OutputRuntime) (b : HostBindings)
    (s : StoreRecord) (f : Frame) (w : HostWorld) (byte : I32) (observation : HostFaultObservation)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 byte))
    (byteFault : BrowserFailedExecution b
      ⟨s,f,[const32 byte,.basic (.call 23)],hitWorld w (if byte=13 then 38 else 39)⟩ observation) :
    BrowserFailedExecution b ⟨s,f,toEList IoBody.emitCharacter,w⟩ observation := by
  let h := hitWorld w (if byte=13 then 38 else 39)
  let branch := if byte=13 then IoBody.crHit else IoBody.ordinaryHit
  let rest := toEList ([.getLocal 0,.call 23]++IoBody.lfCheck)
  have chooseHit : ReduceTrans (s,f,toEList IoBody.hitCheck)
      (s,f,[.basic (.block (.result none) branch)]) := by
    simpa only [IoBody.hitCheck,IoBody.crTest,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,branch] using
      local_eq_if s f 0 byte 13 IoBody.crHit IoBody.ordinaryHit saved
  obtain ⟨selectActs,selectRun,_⟩ := browser_run_of_reduceTrans (reduceTrans_append chooseHit rest) b w
  obtain ⟨hitActs,hit⟩ := emit_character_hit env b s f w byte instanceEq funcs
  have hitRest := browser_run_append (browser_void_block hit) rest
  have start : BrowserRun b (selectActs++([.internal]++hitActs++[.internal]))
      ⟨s,f,toEList IoBody.emitCharacter,w⟩ ⟨s,f,rest,h⟩ := by
    have path := browser_run_trans selectRun hitRest
    simpa only [appendBrowserConfig,IoBody.emitCharacter,rest,toEList,List.map_append,List.append_assoc,
      List.nil_append,branch,h] using path
  have read : ReduceTuple (s,f,rest)
      (s,f,[const32 byte,.basic (.call 23)]++toEList IoBody.lfCheck) := by
    simpa [ReduceTuple,rest,toEList,const32] using
      reduce_append (Reduce.getLocal (s := s) saved)
        (.basic (.call 23)::toEList IoBody.lfCheck : List AdministrativeInstruction)
  exact (byteFault.append (toEList IoBody.lfCheck)).before (BrowserRun.tail start (.internal read))

/-- Complete native24 failure keeps the selected hit and appended byte, while
suspending its optional LF and the original caller. -/
theorem emit_character_output_failure (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (full : 262144≤w.output.length) :
    BrowserFailedExecution b ⟨s,caller,[const32 byte,.basic (.call 24)],w⟩
      ⟨s,{hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]},.outputLimit⟩ := by
  let entry : Frame := ⟨[.int32 byte]++nZeros [],env.inst⟩
  have byteFault := emit_byte_output_failure env b s entry
    (hitWorld w (if byte=13 then 38 else 39)) byte rfl funcs full
  have body := emit_character_failure_from_byte env b s entry w byte _ rfl funcs rfl byteFault
  exact call_native_failed_execution b s caller env.inst 24 env.emitCharacterAddress [.i32] [] []
    IoBody.emitCharacter [.int32 byte] w _ (by rw [instanceEq];exact env.emitCharacterBinding)
    (by rw [funcs];exact env.emitCharacterClosure) rfl body

/-- Complete native24 event-limit failure retains the earlier hit/byte/event;
the optional LF is not executed after the failed first event. -/
theorem emit_character_event_limit_failure (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (outputRoom : w.output.length<262144) (full : 524288≤w.events.length) (noMutations : w.mutations=[]) :
    BrowserFailedExecution b ⟨s,caller,[const32 byte,.basic (.call 24)],w⟩
      ⟨s,emittedWorld (hitWorld w (if byte=13 then 38 else 39)) byte,.eventLimit⟩ := by
  let entry : Frame := ⟨[.int32 byte]++nZeros [],env.inst⟩
  have byteFault := emit_byte_event_limit_failure env b s entry
    (hitWorld w (if byte=13 then 38 else 39)) byte rfl funcs outputRoom full noMutations
  have body := emit_character_failure_from_byte env b s entry w byte _ rfl funcs rfl byteFault
  exact call_native_failed_execution b s caller env.inst 24 env.emitCharacterAddress [.i32] [] []
    IoBody.emitCharacter [.int32 byte] w _ (by rw [instanceEq];exact env.emitCharacterBinding)
    (by rw [funcs];exact env.emitCharacterClosure) rfl body

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.emit_byte_output_failure_body
#print axioms SectorLisp.WasmBridge.emit_byte_event_limit_failure_body
#print axioms SectorLisp.WasmBridge.emit_byte_output_failure
#print axioms SectorLisp.WasmBridge.emit_byte_event_limit_failure

#print axioms SectorLisp.WasmBridge.emit_character_output_failure
#print axioms SectorLisp.WasmBridge.emit_character_event_limit_failure
