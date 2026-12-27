import SectorLispWasm.FieldFailureConditions
import SectorLispWasm.RepairedBrowserWarmup

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler SlispCompiler.Wasm

/-- Every address/CAR/CDR/decoder/require/abort closure comes from the restored
shipped module. No run, failure state or caller continuation is supplied. -/
def initializedFieldFailureRuntime (options : RepairedReader.BrowserWarmup.Options) : FieldFailureRuntime := {
  inst := RepairedInitialization.inst
  funcs := (RepairedReader.BrowserWarmup.runtime options).funcs
  decodeAddress := 8,requireAddress := 5,addrAddress := 9,countAddress := 1,abortAddress := 4,
  carAddress := 10,cdrAddress := 11,
  decodeBinding := rfl,decodeClosure := rfl,requireBinding := rfl,requireClosure := rfl,
  addrBinding := rfl,addrClosure := rfl,countBinding := rfl,abortBinding := rfl,abortClosure := rfl,
  carBinding := rfl,carClosure := rfl,cdrBinding := rfl,cdrClosure := rfl,memoryBinding := rfl
}

/-- The actual restored initialized store has zero allocated cells: every
encodable cell input fails through full native9, CAR10 or CDR11 with code4/index.
All settings are allowed, and the complete store/caller/world are unchanged. -/
theorem initialized_field_count_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (index : Nat) (bound : 32768+4*index<4294967296) (nativeIndex : Nat)
    (selected : nativeIndex=9 ∨ nativeIndex=10 ∨ nativeIndex=11) (world : HostWorld) :
    ∃ actions out hole, BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 (runtimeWord (.cell index)),.basic (.call nativeIndex)],world⟩
      ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 4,.int32 (BitVec.ofNat 32 index)] hole) ∧
      ∀ later final, BrowserRun b later ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ final →
        later=[] ∧ final=⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ := by
  let env := initializedFieldFailureRuntime options
  have state := RepairedReader.BrowserWarmup.restored_state options
  have trigger : FieldFailureTrigger env (RepairedReader.BrowserWarmup.restored options) InitialData.memory
      (runtimeWord (.cell index)) 4 (BitVec.ofNat 32 index) :=
    .count index 0 {((RepairedReader.BrowserWarmup.runtime options).toReadRuntime).countTemplate with val := .int32 (BitVec.ofNat 32 0)}
      rfl state.countLookup rfl bound (by decide) (by omega)
  exact field_calls_terminal env (RepairedReader.BrowserWarmup.restored options) caller InitialData.memory
    (runtimeWord (.cell index)) 4 (BitVec.ofNat 32 index) instanceEq state.funcs trigger nativeIndex selected b world

/-- Any raw non-atom unaligned word reaches decoder8 code6 through the three
full initialized calls, before index computation or cell loads. -/
theorem initialized_field_unaligned_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (p : I32) (notAtom : 32768≤p.toNat) (unaligned : p &&& BitVec.ofNat 32 3 ≠ BitVec.ofNat 32 0)
    (nativeIndex : Nat) (selected : nativeIndex=9 ∨ nativeIndex=10 ∨ nativeIndex=11) (world : HostWorld) :
    ∃ actions out hole, BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 p,.basic (.call nativeIndex)],world⟩
      ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 6,.int32 p] hole) ∧
      ∀ later final, BrowserRun b later ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ final →
        later=[] ∧ final=⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  exact field_calls_terminal (initializedFieldFailureRuntime options) (RepairedReader.BrowserWarmup.restored options)
    caller InitialData.memory p 6 p instanceEq state.funcs (.unaligned notAtom unaligned) nativeIndex selected b world

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_field_count_failure
#print axioms SectorLisp.WasmBridge.initialized_field_unaligned_failure
