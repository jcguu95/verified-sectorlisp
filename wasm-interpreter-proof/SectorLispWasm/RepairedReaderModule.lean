import SectorLispWasm.RepairedReadValueResetCorrect
import SectorLispWasm.BrowserWarmup
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm
/-- The current allocated reader closures for EVERY accepted browser setting.
Only declarations and limit values are supplied, never a future execution. -/
def runtime (options : BrowserWarmup.Options) : ReadRuntime := {
  inst:=RepairedInitialization.inst
  funcs:=RepairedInitialization.allocated.funcs
  writeAddress:=1
  eventAddress:=2
  hitAddress:=3
  emitByteAddress:=23
  emitCharacterAddress:=24
  writeBinding:=by rfl
  eventBinding:=by rfl
  hitBinding:=by rfl
  emitByteBinding:=by rfl
  emitCharacterBinding:=by rfl
  writeClosure:=by rfl
  eventClosure:=by rfl
  hitClosure:=by rfl
  emitByteClosure:=by rfl
  emitCharacterClosure:=by rfl
  readAddress:=0
  requireAddress:=5
  readKeyAddress:=25
  cacheAddress:=7
  readBinding:=by rfl
  requireBinding:=by rfl
  readKeyBinding:=by rfl
  cacheBinding:=by rfl
  readClosure:=by rfl
  requireClosure:=by rfl
  readKeyClosure:=by rfl
  tickAddress:=6
  ensureAddress:=7
  scanAddress:=26
  fuelTemplate:=⟨.mut,.int32 0⟩
  stepsTemplate:=⟨.mut,.int32 0⟩
  countTemplate:=⟨.mut,.int32 0⟩
  cacheTemplate:=⟨.mut,.int32 0⟩
  pendingTemplate:=⟨.mut,.int32 0⟩
  scratchTemplate:=⟨.mut,.int32 0⟩
  cacheIndex:=by rfl
  tickBinding:=by rfl
  tickClosure:=by rfl
  ensureBinding:=by rfl
  ensureClosure:=by rfl
  scanBinding:=by rfl
  scanClosure:=by rfl
  countBinding:=by rfl
  fuelBinding:=by rfl
  stepsBinding:=by rfl
  pendingBinding:=by rfl
  scratchBinding:=by rfl
  memoryBinding:=by rfl
  eqAddress:=27
  internAddress:=28
  objectAddress:=29
  listAddress:=30
  valueAddress:=31
  allocAddress:=12
  frontierTemplate:=⟨.mut,.int32 0⟩
  atomTemplate:=⟨.mut,.int32 0⟩
  heapLimitTemplate:=⟨.mut,.int32 0⟩
  atomLimit:=options.atomLimit
  heapLimit:=options.heapLimit
  builtins:=InitialBuiltins.records
  builtinCount:=InitialBuiltins.count
  builtinExact:=by rfl
  atomLimitFits:=by have h:=options.atomBound; omega
  heapLimitFits:=by have h:=options.heapBound; omega
  eqBinding:=by rfl
  eqClosure:=by rfl
  internBinding:=by rfl
  internClosure:=by rfl
  objectBinding:=by rfl
  objectClosure:=by rfl
  listBinding:=by rfl
  listClosure:=by rfl
  valueBinding:=by rfl
  valueClosure:=by rfl
  allocBinding:=by rfl
  allocClosure:=by rfl
  frontierBinding:=by rfl
  atomBinding:=by rfl
  heapLimitBinding:=by rfl
 }

theorem functions (options : BrowserWarmup.Options) :
    (runtime options).funcs=RepairedInitialization.allocated.funcs := rfl
/-- Host assignments to the current deterministic initialized store. -/
def configured (options : BrowserWarmup.Options) : StoreRecord :=
  { RepairedData.store with globals := ((RepairedData.store.globals.set 3 ⟨.mut,.int32 (BitVec.ofNat 32 options.fuel)⟩).set 5 ⟨.mut,.int32 (BitVec.ofNat 32 options.heapLimit)⟩).set 6 ⟨.mut,.int32 (BitVec.ofNat 32 options.atomLimit)⟩ }

theorem configured_globals (options : BrowserWarmup.Options) :
    (configured options).globals=
      ((RepairedInitialization.allocated.globals.set 3 ⟨.mut,.int32 (BitVec.ofNat 32 options.fuel)⟩).set
        5 ⟨.mut,.int32 (BitVec.ofNat 32 options.heapLimit)⟩).set
        6 ⟨.mut,.int32 (BitVec.ofNat 32 options.atomLimit)⟩ := by
  unfold configured
  rw [RepairedData.frame.2.2]

theorem configured_state (options : BrowserWarmup.Options) :
    ReadRuntimeState (runtime options) 0 options.fuel 478 0 0 0 0
      (configured options) InitialData.memory := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,by decide,?_,?_⟩,?_,?_,?_,by decide⟩
  · exact RepairedData.frame.1
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · have h:=options.fuelBound; omega
  · exact RepairedData.memory_lookup
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl

/-- The current reader profile has BOTH the complete original source names and
separate fast twelve-name pointer table in actual initialized memory. -/
theorem initial_memory (options : BrowserWarmup.Options) :
    ReadMemory (runtime options) (fun _=>none) 0 478 [] InitialData.memory := by
  refine ⟨InitialBuiltins.stored,?_,?_,heapStored_empty _ _,?_,?_,?_⟩
  · simpa only [List.append_nil] using InternFallbackRepair.full_names_stored
  · intro j offset name found
    exact (InitialBuiltins.names j offset name found).2.2
  · rw [InitialData.memory_length]; exact Nat.le_refl _
  · intro index before; omega
  · intro address afterEnd below
    rw [InitialData.byte_view]
    simp only [show ¬address<478 by omega,ite_false,show ¬(32768≤address) by omega,
      false_and,ite_false]

theorem initial_reader (options : BrowserWarmup.Options) :
    ReadRuntimeState (runtime options) 0 options.fuel 478 0 0 0 0
      (configured options) InitialData.memory ∧
    ReadMemory (runtime options) (fun _=>none) 0 478 [] InitialData.memory :=
  ⟨configured_state options,initial_memory options⟩

/-- Every finite original READ derivation supplies the cost for actual native31
with current closures, raw pending reset, complete names and exact I/O/state.
The uniform represented resource contract remains explicit. This does NOT prove
that browser warm-up supplies all source/host/resource contracts. -/
theorem shipped_read (options : BrowserWarmup.Options) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (readRawState st) out value events) :
    ∃ cost, ReadCost browserReaderContext (readRawState st) out value events cost ∧
      ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
        (dynamic : List (Nat × List X86.Byte)),
        ReaderInputs (runtime options) bounds st out cost s caller m w fuel steps dynamic →
        ReaderResult (runtime options) bounds b (readRawState st) out value events cost
          [.basic (.call 31)] s caller m w fuel steps :=
  read_value_reset_simulation (runtime options) bounds b source
end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.runtime
#print axioms SectorLisp.WasmBridge.RepairedReader.functions
#print axioms SectorLisp.WasmBridge.RepairedReader.configured_globals
#print axioms SectorLisp.WasmBridge.RepairedReader.configured_state
#print axioms SectorLisp.WasmBridge.RepairedReader.initial_memory
#print axioms SectorLisp.WasmBridge.RepairedReader.initial_reader
#print axioms SectorLisp.WasmBridge.RepairedReader.shipped_read
