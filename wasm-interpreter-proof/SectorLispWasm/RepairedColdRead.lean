import SectorLispWasm.RepairedBrowserWarmup
import SectorLispWasm.InitialSource
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedReader.ColdRead
open Wasm SlispCompiler.Wasm

/-- The exact browser scratch address and any finite admitted token budget.
The initial memory is one page; growth is supplied by the actual scanner. -/
def bounds (options : SectorLisp.WasmBridge.BrowserWarmup.Options) (maxToken : Nat)
    (fits : maxToken < 32768) : ScanBounds := {
  scratch := cellAddress options.heapLimit
  maxToken := maxToken
  maxPages := ceilingPages (cellAddress options.heapLimit+maxToken+1)
  addressBound := by have h:=options.heapBound; unfold cellAddress; omega
  pageBound := Nat.le_refl _
  pagesFit := by have h:=options.heapBound; unfold ceilingPages cellAddress; omega
}

theorem initial_scan_memory (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (maxToken : Nat) (fits : maxToken < 32768) :
    ScanMemory (bounds options maxToken fits) InitialData.memory := by
  refine ⟨by rfl,⟨1,?_,?_⟩,?_⟩
  · rw [InitialData.memory_length]; rfl
  · change 1≤ceilingPages (cellAddress options.heapLimit+maxToken+1)
    unfold ceilingPages cellAddress; omega
  · change decide (ceilingPages (cellAddress options.heapLimit+maxToken+1)≤2048)=true
    simp only [decide_eq_true_eq]
    have h:=options.heapBound; unfold ceilingPages cellAddress; omega

theorem limits (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (maxToken : Nat) (fits : maxToken < 32768) :
    ReadLimits (RepairedReader.runtime options) (bounds options maxToken fits) := by
  refine ⟨fits,Nat.le_refl _,options.atomBound,?_⟩
  change options.atomLimit≤cellAddress options.heapLimit
  have h:=options.atomBound; unfold cellAddress; omega

/-- Genuine initialized entry contracts; there is no scratch capacity premise. -/
theorem inputs (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (maxToken : Nat) (fits : maxToken < 32768) (world : X86.BiosWorld)
    (out : AssemblyReader.ReaderState) (cost : Nat) (caller : Frame) (host : HostWorld)
    (heapSpace : out.eval.data.next≤options.heapLimit) (atomSpace : out.finish≤options.atomLimit)
    (queueBound : world.keys.length≤maxToken) (enough : world.keys.length+cost≤options.fuel)
    (instanceEq : caller.inst=RepairedInitialization.inst) (input : ScanInput host world.keys)
    (valid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127) (noMutations : host.mutations=[])
    (outputRoom : host.output.length+(world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : host.events.length+(world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ReaderInputs (RepairedReader.runtime options) (bounds options maxToken fits)
      (InitialSource.reader world) out cost (BrowserWarmup.restored options) caller
      InitialData.memory host options.fuel 0 [] := by
  refine ⟨BrowserWarmup.restored_state options,⟨?_,initial_memory options⟩,
    initial_scan_memory options maxToken fits,limits options maxToken fits,heapSpace,atomSpace,
    queueBound,enough,instanceEq,input,valid,noMutations,outputRoom,eventRoom⟩
  simp only [InitialSource.reader,List.append_nil]

/-- Complete initialized current native31 execution from the original source READ.
Only source output bounds, finite fuel and the concrete host queue contract remain. -/
theorem initialized_read (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (maxToken : Nat) (fits : maxToken < 32768) (world : X86.BiosWorld)
    {out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (InitialSource.reader world) out value events) :
    ∃ cost, ReadCost browserReaderContext (InitialSource.reader world) out value events cost ∧
      ∀ (b : HostBindings) (caller : Frame) (host : HostWorld),
      out.eval.data.next≤options.heapLimit → out.finish≤options.atomLimit → world.keys.length≤maxToken →
      world.keys.length+cost≤options.fuel → caller.inst=RepairedInitialization.inst → ScanInput host world.keys →
      (∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127) → host.mutations=[] →
      host.output.length+(world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144 →
      host.events.length+(world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288 →
      ReaderResult (RepairedReader.runtime options) (bounds options maxToken fits) b
        (InitialSource.reader world) out value events cost [.basic (.call 31)]
        (BrowserWarmup.restored options) caller InitialData.memory host options.fuel 0 := by
  obtain ⟨cost,sourceCost⟩:=read_cost_exists browserReaderContext source
  refine ⟨cost,sourceCost,?_⟩
  intro b caller host heap atom queue fuel inst input valid mutations output eventsRoom
  have resources:=inputs options maxToken fits world out cost caller host heap atom queue fuel inst input valid mutations output eventsRoom
  have raw : readRawState (InitialSource.reader world)=InitialSource.reader world := rfl
  have sourceCost' : ReadCost browserReaderContext (readRawState (InitialSource.reader world)) out value events cost := by
    simpa only [raw] using sourceCost
  simpa only [raw] using read_value_reset_cost_simulation (RepairedReader.runtime options) (bounds options maxToken fits) b
    sourceCost' (BrowserWarmup.restored options) caller InitialData.memory host options.fuel 0 [] resources

/-- Positive heap settings really put scratch beyond the initial one-page memory. -/
theorem scratch_beyond_initial (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (positive : 0<options.heapLimit) : lengthMem InitialData.memory<cellAddress options.heapLimit := by
  rw [InitialData.memory_length]; unfold cellAddress; omega

end SectorLisp.WasmBridge.RepairedReader.ColdRead
#print axioms SectorLisp.WasmBridge.RepairedReader.ColdRead.initial_scan_memory
#print axioms SectorLisp.WasmBridge.RepairedReader.ColdRead.limits
#print axioms SectorLisp.WasmBridge.RepairedReader.ColdRead.inputs
#print axioms SectorLisp.WasmBridge.RepairedReader.ColdRead.initialized_read
#print axioms SectorLisp.WasmBridge.RepairedReader.ColdRead.scratch_beyond_initial
