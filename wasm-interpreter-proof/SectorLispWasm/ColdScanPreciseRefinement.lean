import SectorLispWasm.ColdScanPreciseCost
import SectorLispWasm.ScanCorrect

namespace SectorLisp.WasmBridge.ColdScanner
open Wasm

/-- Complete native scanner refinement: represented token, exact raw cache/normalized lookahead,
original remaining input, ordered echo/events, exact fuel/steps and preservation below scratch.
The successful ORIGINAL finite scanToken is the source premise; no machine child run is assumed. -/
theorem precise_scan_refines (env : ScanRuntime) (bounds : ScanBounds) (b : HostBindings) (count : Nat)
    (pending : X86.Byte) (token : List X86.Byte) (keys : List X86.BiosKey) (result : X86.TokenScanResult)
    (source : X86.scanToken pending token keys=some result)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps cache : I32)
    (state : ScanRuntimeState env count fuel steps cache (extendedByte pending) (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : ScanMemory bounds m) (stored : TokenStored m bounds.scratch token)
    (budget : token.length+keys.length≤bounds.maxToken) (enough : result.consumed≤fuel) (instEq : caller.inst=env.inst)
    (input : ScanInput w keys) (valid : ∀ key∈keys, key.scan=0 ∧ key.ascii.toNat≤127) (noMutations : w.mutations=[])
    (outRoom : w.output.length+(keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : w.events.length+(keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ∃ acts s' m' w', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 26)],w⟩
      ⟨s',caller,[const32 (BitVec.ofNat 32 result.token.length)],w'⟩ ∧
      ScanRuntimeState env count (fuel-result.consumed) (steps+BitVec.ofNat 32 result.consumed)
        (BitVec.ofNat 32 result.cache.word.toNat) (extendedByte result.pending) (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      ScanMemory bounds m' ∧ SectorLisp.WasmBridge.TokenStored m' bounds.scratch result.token ∧ ScanEffects w w' (keys.take result.consumed) ∧
      ScanInput w' result.remaining ∧ w'.position=w.position+result.consumed ∧ ScanPreserves m m' bounds.scratch ∧ ScanStoreFrame s s' ∧ lengthMem m≤lengthMem m' := by
  obtain ⟨acts,s',m',w',run,state',memory',stored',effects,frame,storeFrame,growth⟩:=
    (precise_scan_correct env bounds b count pending token keys result source) s caller m w fuel steps cache
      state memory stored budget enough instEq input valid noMutations outRoom eventRoom
  obtain ⟨_,consumedBound,remaining⟩:=X86.scan_token_consumed source
  refine ⟨acts,s',m',w',run,state',memory',stored'.strict (X86.scan_token_nonempty source),effects,?_,?_,frame,storeFrame,growth⟩
  · rw [remaining]; exact input.afterEffects effects consumedBound
  · rw [effects.position,List.length_take,Nat.min_eq_left consumedBound]

end SectorLisp.WasmBridge.ColdScanner
#print axioms SectorLisp.WasmBridge.ColdScanner.precise_scan_refines
