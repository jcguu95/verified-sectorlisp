import SectorLispWasm.EmitFailure
import SectorLispWasm.PutExecution

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- The complete emitByte body reaches its event call after the actual byte
write, preserving the native frame and the updated output observation. -/
theorem emit_byte_event_prefix (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 byte)) (outputRoom : w.output.length<262144) :
    ∃ actions, BrowserRun b actions ⟨s,f,toEList IoBody.emitByte,w⟩
      ⟨s,f,[const32 1,const32 byte,const32 0,const32 2,.basic (.call 2)],
        {w with output := w.output++[byte]}⟩ := by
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
  exact ⟨_,BrowserRun.tail (browser_run_trans first writeRest) (.internal readEvent)⟩

/-- The complete emitCharacter body selects its actual hit, enters and exits
the void block, then reaches native23 with LF still saved as a suffix. -/
theorem emit_character_byte_prefix (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (byte : I32)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (saved : f.locs[0]?=some (.int32 byte)) :
    ∃ actions, BrowserRun b actions ⟨s,f,toEList IoBody.emitCharacter,w⟩
      ⟨s,f,[const32 byte,.basic (.call 23)]++toEList IoBody.lfCheck,
        hitWorld w (if byte=13 then 38 else 39)⟩ := by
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
    simpa [ReduceTuple,rest,toEList,const32] using reduce_append (Reduce.getLocal (s := s) saved)
      (.basic (.call 23)::toEList IoBody.lfCheck : List AdministrativeInstruction)
  exact ⟨_,BrowserRun.tail start (.internal read)⟩

/-- The actual put32 body reaches native24 before executing any packed-register
arithmetic; its remaining suffix is retained at failure. -/
theorem put_character_prefix (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (byte : I32) (saved : f.locs[1]?=some (.int32 byte)) :
    BrowserRun b [.internal] ⟨s,f,toEList IoBody.put,w⟩
      ⟨s,f,[const32 byte,.basic (.call 24)]++toEList putSuffix,w⟩ := by
  have read : ReduceTuple (s,f,toEList IoBody.put)
      (s,f,[const32 byte,.basic (.call 24)]++toEList putSuffix) := by
    rw [put_body_exact]
    exact reduce_append (Reduce.getLocal saved) ([.basic (.call 24)]++toEList putSuffix)
  exact BrowserRun.tail (.refl _) (.internal read)

/-- A composition helper lifts a constructed event failure through complete
native23. Concrete source-state entry theorems construct that event failure. -/
theorem emit_byte_from_event_failure (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32) (observation : HostFaultObservation)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (outputRoom : w.output.length<262144)
    (eventFailure : ∀ f, f.inst=env.inst → BrowserFailedExecution b
      ⟨s,f,[const32 1,const32 byte,const32 0,const32 2,.basic (.call 2)],
        {w with output := w.output++[byte]}⟩ observation) :
    BrowserFailedExecution b ⟨s,caller,[const32 byte,.basic (.call 23)],w⟩ observation := by
  let entry : Frame := ⟨[.int32 byte]++nZeros [],env.inst⟩
  obtain ⟨actions,beforeEvent⟩ := emit_byte_event_prefix env b s entry w byte rfl funcs rfl outputRoom
  have body := (eventFailure entry rfl).before beforeEvent
  exact call_native_failed_execution b s caller env.inst 23 env.emitByteAddress [.i32] [] []
    IoBody.emitByte [.int32 byte] w observation (by rw [instanceEq];exact env.emitByteBinding)
    (by rw [funcs];exact env.emitByteClosure) rfl body

/-- A composition helper retains hit/optional LF while lifting constructed
native23 failure through complete native24, with the caller suspended. -/
theorem emit_character_from_byte_failure (env : OutputRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (byte : I32) (observation : HostFaultObservation)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (byteFailure : ∀ f, f.inst=env.inst → BrowserFailedExecution b
      ⟨s,f,[const32 byte,.basic (.call 23)],hitWorld w (if byte=13 then 38 else 39)⟩ observation) :
    BrowserFailedExecution b ⟨s,caller,[const32 byte,.basic (.call 24)],w⟩ observation := by
  let entry : Frame := ⟨[.int32 byte]++nZeros [],env.inst⟩
  obtain ⟨actions,beforeByte⟩ := emit_character_byte_prefix env b s entry w byte rfl funcs rfl
  have body := ((byteFailure entry rfl).append (toEList IoBody.lfCheck)).before beforeByte
  exact call_native_failed_execution b s caller env.inst 24 env.emitCharacterAddress [.i32] [] []
    IoBody.emitCharacter [.int32 byte] w observation (by rw [instanceEq];exact env.emitCharacterBinding)
    (by rw [funcs];exact env.emitCharacterClosure) rfl body

/-- A composition helper retains the actual put32 suffix and caller, without
computing or fabricating a return value after a failed native24 call. -/
theorem put_from_character_failure (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (registers byte : I32) (observation : HostFaultObservation)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (characterFailure : ∀ f, f.inst=env.inst → BrowserFailedExecution b
      ⟨s,f,[const32 byte,.basic (.call 24)],w⟩ observation) :
    BrowserFailedExecution b ⟨s,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      observation := by
  let entry : Frame := ⟨[.int32 registers,.int32 byte]++nZeros [],env.inst⟩
  have body := ((characterFailure entry rfl).append (toEList putSuffix)).before
    (put_character_prefix b s entry w byte rfl)
  exact call_native_failed_execution b s caller env.inst 32 env.putAddress [.i32,.i32] [.i32] []
    IoBody.put [.int32 registers,.int32 byte] w observation (by rw [instanceEq];exact env.putBinding)
    (by rw [funcs];exact env.putClosure) rfl body

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.emit_byte_event_prefix
#print axioms SectorLisp.WasmBridge.emit_character_byte_prefix
#print axioms SectorLisp.WasmBridge.put_character_prefix
#print axioms SectorLisp.WasmBridge.emit_byte_from_event_failure
#print axioms SectorLisp.WasmBridge.emit_character_from_byte_failure
#print axioms SectorLisp.WasmBridge.put_from_character_failure
