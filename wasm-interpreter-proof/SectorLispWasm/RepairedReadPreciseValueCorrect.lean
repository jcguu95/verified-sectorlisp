import SectorLispWasm.RepairedReadPreciseMutualCorrect
import SectorLispWasm.RepairedReadScannerPrecise
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadValueEntry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual read_value31 simulation with its explicit raw-cache/source pending entry contract. -/
def PreciseReadValueSimulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  st.pending=BitVec.ofNat 8 st.eval.cache.toNat →
  ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte)), PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
    ReaderResult env bounds b st out value events cost [.basic (.call 31)] s caller m w fuel steps

/-- Every finite source READ cost derivation is realized by the actual native read_value31 call.
The reset, full scanner, mutually recursive object reader and original caller return are constructed. -/
theorem read_precise_value_cost_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext st out value events cost) :
    PreciseReadValueSimulation env bounds b st out value events cost := by
  cases source with
  | @token st result out value events childCost parsed childBudget =>
    intro compatible s caller m w fuel steps dynamic inputs
    let f:=readValueFrame env
    have scanSource:=ReadSourceEffects.scan browserReaderContext st result parsed
    obtain ⟨childConsumed,childSource,childBound,childPositive⟩:=read_object_cost_observations _ childBudget
    have allSource:=scanSource.trans childSource
    obtain ⟨frontier,table,heapBelow⟩:=inputs.scanLayout allSource
    obtain ⟨scanActions,sScan,mScan,wScan,scanRun,scanState,scanMemory,scanPages,stored,nonzero,
        scanInput,position,output,events,mutations,growth,scanGlobals,scanBytes⟩:=
      read_scan_precise_refines env bounds b st result parsed s f m w fuel steps dynamic inputs.state inputs.representation
        inputs.scanMemory inputs.queueBound (by have h:=inputs.enough; omega)
        rfl inputs.input inputs.valid inputs.noMutations inputs.outputRoom inputs.eventRoom frontier table heapBelow
    have scanFrame:=browser_run_reader_frame scanRun
    have scanEffects : ScanEffects w wScan (st.eval.world.keys.take result.consumed) := by
      refine ⟨?_,?_,scanFrame.1,?_,mutations⟩
      · simpa only [AssemblyReader.scanRequests] using output
      · simpa only [AssemblyReader.scanEvents] using events
      · simpa only [List.length_take,Nat.min_eq_left scanSource.bound] using position
    have tokenBound : result.token.length≤bounds.maxToken := by
      have bound:=read_scan_token_bound st.pending [] st.eval.world.keys result parsed
      simp only [List.length_nil,Nat.zero_add] at bound
      exact Nat.le_trans bound inputs.queueBound
    have childInputs:=inputs.afterPrefix scanSource scanEffects scanState scanMemory scanPages growth
      (childCaller:=f) (childCost:=childCost) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨childActions,s',m',w',dynamic',nChild,childRun,state',memory',pages',childGrowth,
        childEffectsSource,childEffects,input',childGlobals,childBytes⟩:=
      (read_precise_object_cost_simulation env bounds b childBudget) sScan f mScan wScan (fuel-result.consumed)
        (steps+BitVec.ofNat 32 result.consumed) dynamic childInputs stored nonzero tokenBound
    have body : BrowserRun b (scanActions++childActions)
        ⟨s,f,[const32 0,.basic (.call 26),.basic (.call 29)],w⟩
        ⟨s',f,[const32 (runtimeWord value)],w'⟩ :=
      browser_run_trans (browser_run_append scanRun [.basic (.call 29)]) childRun
    have returned:=browser_native_return b s s' caller f f w w' _ _ (runtimeWord value) body
    have entered:=read_value_entry env st s caller m fuel steps bounds.scratch inputs.state compatible inputs.instanceEq
    obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
    have full:=browser_run_trans entryRun returned
    obtain ⟨sourceEffects,effects⟩:=read_effects_trans scanSource childEffectsSource scanEffects childEffects
    have fuelEq : fuel-result.consumed-childCost=fuel-(result.consumed+childCost) := by omega
    have stepsEq : steps+BitVec.ofNat 32 result.consumed+BitVec.ofNat 32 childCost=
        steps+BitVec.ofNat 32 (result.consumed+childCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
    refine ⟨entryActions++(scanActions++childActions++[.internal,.internal]),s',m',w',dynamic',result.consumed+nChild,?_,?_,memory',pages',
      Nat.le_trans growth childGrowth,sourceEffects,effects,input',(ReaderStoreFrame.ofScan scanGlobals).trans childGlobals,scanBytes.trans childBytes⟩
    · simpa only [toEList,List.map_cons,List.map_nil,const32,f] using full
    · simpa only [fuelEq,stepsEq] using state'

/-- The original finite READ relation supplies its own finite cost and complete native simulation.
No scanner/object/list execution oracle is assumed. Raw-cache pending entry compatibility,
concrete runtime representation and sufficient finite resources are explicit. -/
theorem read_precise_value_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext st out value events) :
    ∃ cost, ReadCost browserReaderContext st out value events cost ∧
      PreciseReadValueSimulation env bounds b st out value events cost := by
  obtain ⟨cost,budget⟩:=read_cost_exists browserReaderContext source
  exact ⟨cost,budget,read_precise_value_cost_simulation env bounds b budget⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_value_cost_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_value_simulation
