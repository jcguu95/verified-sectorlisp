import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadValueReset
import SectorLispWasm.RepairedReadValueCorrect
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Source metadata at the actual native31 boundary: raw cache low byte, retaining
heap, world, ordered names and frontier. This does not change the original Read relation. -/
def readRawState (st : AssemblyReader.ReaderState) : AssemblyReader.ReaderState :=
  {st with pending:=BitVec.ofNat 8 st.eval.cache.toNat}

/-- Every finite source READ constructs the actual scanner/object body, for arbitrary
source pending. All scanner and mutual object/list children are discharged. -/
theorem read_value_body_cost_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext st out value events cost) :
    ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
      (dynamic : List (Nat × List X86.Byte)), ReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
      ReaderResult env bounds b st out value events cost
        (toEList [.const (.int32 0),.call 26,.call 29]) s caller m w fuel steps := by
  cases source with
  | @token st result out value events childCost parsed childBudget =>
    intro s caller m w fuel steps dynamic inputs
    let f:=caller
    have scanSource:=ReadSourceEffects.scan browserReaderContext st result parsed
    obtain ⟨childConsumed,childSource,childBound,childPositive⟩:=read_object_cost_observations _ childBudget
    have allSource:=scanSource.trans childSource
    obtain ⟨frontier,table,heapBelow⟩:=inputs.scanLayout allSource
    obtain ⟨scanActions,sScan,mScan,wScan,scanRun,scanState,scanMemory,scanPages,stored,nonzero,
        scanInput,position,output,events,mutations,growth,scanGlobals,scanBytes⟩:=
      read_scan_refines env bounds b st result parsed s f m w fuel steps dynamic inputs.state inputs.representation
        inputs.scanMemory inputs.scratchCapacity inputs.queueBound (by have h:=inputs.enough; omega)
        inputs.instanceEq inputs.input inputs.valid inputs.noMutations inputs.outputRoom inputs.eventRoom frontier table heapBelow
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
      (childCaller:=f) (childCost:=childCost) inputs.instanceEq (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨childActions,s',m',w',dynamic',nChild,childRun,state',memory',pages',childGrowth,
        childEffectsSource,childEffects,input',childGlobals,childBytes⟩:=
      (read_object_cost_simulation env bounds b childBudget) sScan f mScan wScan (fuel-result.consumed)
        (steps+BitVec.ofNat 32 result.consumed) dynamic childInputs stored nonzero tokenBound
    have body : BrowserRun b (scanActions++childActions)
        ⟨s,f,[const32 0,.basic (.call 26),.basic (.call 29)],w⟩
        ⟨s',f,[const32 (runtimeWord value)],w'⟩ :=
      browser_run_trans (browser_run_append scanRun [.basic (.call 29)]) childRun
    obtain ⟨sourceEffects,effects⟩:=read_effects_trans scanSource childEffectsSource scanEffects childEffects
    have fuelEq : fuel-result.consumed-childCost=fuel-(result.consumed+childCost) := by omega
    have stepsEq : steps+BitVec.ofNat 32 result.consumed+BitVec.ofNat 32 childCost=
        steps+BitVec.ofNat 32 (result.consumed+childCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
    refine ⟨scanActions++childActions,s',m',w',dynamic',result.consumed+nChild,?_,?_,memory',pages',
      Nat.le_trans growth childGrowth,sourceEffects,effects,input',(ReaderStoreFrame.ofScan scanGlobals).trans childGlobals,scanBytes.trans childBytes⟩
    · simpa only [toEList,List.map_cons,List.map_nil,const32,f] using body
    · simpa only [fuelEq,stepsEq] using state'

/-- Entry resources construct the post-reset body resources; no future state is assumed. -/
theorem ReaderInputs.afterPendingReset {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {cost : Nat} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32} {dynamic : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic) :
    ReaderInputs env bounds (readRawState st) out cost
      (readResetStore env s (extendedByte st.pending) (extendedByte (readRawState st).pending))
      caller m w fuel steps dynamic := by
  exact {
    state:=inputs.state.afterPendingReset
    representation:=⟨inputs.representation.records,inputs.representation.memory⟩
    scanMemory:=inputs.scanMemory
    scratchCapacity:=inputs.scratchCapacity
    limits:=inputs.limits
    heapSpace:=inputs.heapSpace
    atomSpace:=inputs.atomSpace
    queueBound:=inputs.queueBound
    enough:=inputs.enough
    instanceEq:=inputs.instanceEq
    input:=inputs.input
    valid:=inputs.valid
    noMutations:=inputs.noMutations
    outputRoom:=inputs.outputRoom
    eventRoom:=inputs.eventRoom }

/-- Complete actual native31 for arbitrary OLD pending. Its real prefix resets pending
once; finite original READ from that raw-byte metadata constructs every body child and
normal caller return. The original entry state/resources, not a post-reset oracle, suffice. -/
theorem read_value_reset_cost_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte))
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic) :
    ReaderResult env bounds b (readRawState st) out value events cost
      [.basic (.call 31)] s caller m w fuel steps := by
  let f:=readValueFrame env
  let reset:=readResetStore env s (extendedByte st.pending) (extendedByte (readRawState st).pending)
  have resetInputs:=inputs.afterPendingReset
  have bodyInputs : ReaderInputs env bounds (readRawState st) out cost reset f m w fuel steps dynamic :=
    {resetInputs with instanceEq:=rfl}
  obtain ⟨bodyActions,s',m',w',dynamic',consumed,body,state',memory',pages',growth,sourceEffects,effects,input',bodyGlobals,bodyBytes⟩:=
    read_value_body_cost_simulation env bounds b source reset f m w fuel steps dynamic bodyInputs
  have returned:=browser_native_return b reset s' caller f f w w' _ _ (runtimeWord value) body
  have entered:=read_value_reset_entry env st s caller m fuel steps bounds.scratch inputs.state inputs.instanceEq
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have full:=browser_run_trans entryRun returned
  refine ⟨entryActions++(bodyActions++[.internal,.internal]),s',m',w',dynamic',consumed,
    full,state',memory',pages',growth,sourceEffects,effects,input',?_,bodyBytes⟩
  intro index h1 h2 h3 h4 h7 h8
  rw [bodyGlobals index h1 h2 h3 h4 h7 h8]
  exact global_write_other s 8 index {env.pendingTemplate with val:=.int32 (extendedByte st.pending)}
    (.int32 (extendedByte (readRawState st).pending)) h8.symm

/-- The original finite READ supplies its own cost at the raw-byte call boundary. -/
theorem read_value_reset_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (readRawState st) out value events) :
    ∃ cost, ReadCost browserReaderContext (readRawState st) out value events cost ∧
      ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
        (dynamic : List (Nat × List X86.Byte)), ReaderInputs env bounds st out cost s caller m w fuel steps dynamic →
        ReaderResult env bounds b (readRawState st) out value events cost [.basic (.call 31)] s caller m w fuel steps := by
  obtain ⟨cost,budget⟩:=read_cost_exists browserReaderContext source
  exact ⟨cost,budget,read_value_reset_cost_simulation env bounds b budget⟩

end SectorLisp.WasmBridge.RepairedReader

#print axioms SectorLisp.WasmBridge.RepairedReader.read_value_body_cost_simulation

#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderInputs.afterPendingReset

#print axioms SectorLisp.WasmBridge.RepairedReader.read_value_reset_cost_simulation

#print axioms SectorLisp.WasmBridge.RepairedReader.read_value_reset_simulation
