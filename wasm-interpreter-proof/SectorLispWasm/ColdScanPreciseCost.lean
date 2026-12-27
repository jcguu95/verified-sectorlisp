import SectorLispWasm.ColdScanPrefix
import SectorLispWasm.ScanStoreFrame
import SectorLispWasm.ReadMemoryFrame

namespace SectorLisp.WasmBridge.ColdScanner
open Wasm

/-- Exact consumed-prefix fuel with the original remaining queue, concrete complete machine state, and no child-run oracle. -/
def PreciseScanSimulation (env : ScanRuntime) (bounds : ScanBounds) (b : HostBindings) (count : Nat)
    (pending : X86.Byte) (token : List X86.Byte) (keys : List X86.BiosKey) (result : X86.TokenScanResult) : Prop :=
  ∀ (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps cache : I32),
    ScanRuntimeState env count fuel steps cache (extendedByte pending) (BitVec.ofNat 32 bounds.scratch) s m →
    ScanMemory bounds m → TokenStored m bounds.scratch token →
    token.length+keys.length≤bounds.maxToken → result.consumed≤fuel → caller.inst=env.inst →
    ScanInput w keys → (∀ key∈keys, key.scan=0 ∧ key.ascii.toNat≤127) → w.mutations=[] →
    w.output.length+(keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144 →
    w.events.length+(keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288 →
    ∃ acts s' m' w', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 26)],w⟩
      ⟨s',caller,[const32 (BitVec.ofNat 32 result.token.length)],w'⟩ ∧
      ScanRuntimeState env count (fuel-result.consumed) (steps+BitVec.ofNat 32 result.consumed)
        (BitVec.ofNat 32 result.cache.word.toNat) (extendedByte result.pending) (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      ScanMemory bounds m' ∧ TokenStored m' bounds.scratch result.token ∧ ScanEffects w w' (keys.take result.consumed) ∧ ScanPreserves m m' bounds.scratch ∧ ScanStoreFrame s s' ∧ lengthMem m≤lengthMem m'

/-- Full recursive actual native scan26 correctness against the EXISTING successful scanToken.
The source input-list induction supplies every recursive call and discharges both repeat helpers.
Fuel consumption is exactly the original consumed prefixRun length, not an assumed machine budget. -/
theorem precise_scan_correct (env : ScanRuntime) (bounds : ScanBounds) (b : HostBindings) (count : Nat)
    (pending : X86.Byte) (token : List X86.Byte) (keys : List X86.BiosKey) (result : X86.TokenScanResult)
    (source : X86.scanToken pending token keys=some result) :
    PreciseScanSimulation env bounds b count pending token keys result := by
  induction keys generalizing pending token result with
  | nil => simp [X86.scanToken] at source
  | cons key rest ih =>
    intro s caller m w fuel steps cache state memory stored budget enough instEq input valid noMutations outRoom eventRoom
    have consumedPositive := (X86.scan_token_consumed source).1
    have positive : 0<fuel := by omega
    have fits : token.length≤bounds.maxToken := by simp only [List.length_cons] at budget; omega
    have headValid := valid key (by simp)
    have headOut : w.output.length+(AssemblyReader.keyRequests browserReaderContext key).length≤262144 := by
      simp only [List.flatMap_cons,List.length_append] at outRoom; omega
    have headEvent : w.events.length+(AssemblyReader.keyEvents browserReaderContext key).length≤524288 := by
      simp only [List.flatMap_cons,List.length_append] at eventRoom; omega
    obtain ⟨prefixActs,prefixRun,state1,memory1,stored1,length1,old1,key1,inst1,effects1⟩:=
      scan_iteration_prefix env bounds b s caller m count fuel steps cache pending token key w
        state memory stored fits instEq positive input.head headValid.1 headValid.2 noMutations headOut headEvent
    let s1:=scanNextStore env s m fuel bounds.scratch steps cache pending token key
    let f1:=scanNextFrame env token pending key
    let m1:=scanPreparedMemory m bounds.scratch token pending
    let w1:=readKeyWorld w (extendedByte key.ascii)
    have appendedBound : (X86.appendTokenByte pending token).length+rest.length≤bounds.maxToken := by
      have append:=scan_append_length_bound pending token
      simp only [List.length_cons] at budget
      omega
    have input1 : ScanInput w1 rest := input.afterKey
    have validRest : ∀ k∈rest, k.scan=0 ∧ k.ascii.toNat≤127 := fun k found=>valid k (by simp [found])
    have mutations1 : w1.mutations=[] := effects1.mutations.trans noMutations
    have outRest : w1.output.length+(rest.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144 := by
      dsimp only [w1]
      have length:=effects1.output_length
      simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,Nat.add_zero] at length outRoom
      omega
    have eventRest : w1.events.length+(rest.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288 := by
      dsimp only [w1]
      have length:=effects1.events_length
      simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,Nat.add_zero] at length eventRoom
      omega
    by_cases more : X86.tokenDecisionTarget pending (X86.normalizeEchoByte key.ascii)=88
    · rw [X86.scan_token_more pending token key rest more] at source
      cases nextSource : X86.scanToken (X86.normalizeEchoByte key.ascii) (X86.appendTokenByte pending token) rest with
      | none => simp [nextSource] at source
      | some next =>
        have same : {next with consumed:=next.consumed+1}=result := by simpa only [nextSource,Option.map_some,Option.some.injEq] using source
        cases same
        let rule : I32 := if pending.toNat≤32 then 25 else 26
        let w2:=hitWorld w1 rule
        obtain ⟨childActs,s',m',w',child,state',memory',stored',effects',frame',storeFrame',growth'⟩:=
          (ih _ _ _ nextSource) s1 f1 m1 w2 (fuel-1) (steps+1) (BitVec.ofNat 32 key.word.toNat)
            state1 memory1 stored1 appendedBound (by change next.consumed+1≤fuel at enough; omega) inst1
            (input1.hit rule) validRest mutations1 outRest eventRest
        have sourceConditions := (scan_source_continuation pending (X86.normalizeEchoByte key.ascii)).2 more
        have suffix : ∃ acts, BrowserRun b acts
            ⟨s1,caller,[.local 1 f1 [.label 1 [] (toEList scanTerminalRest)]],w1⟩
            ⟨s',caller,[const32 (BitVec.ofNat 32 next.token.length)],w'⟩ := by
          by_cases space : pending.toNat≤32
          · have child' : BrowserRun b childActs
                ⟨s1,f1,[const32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length),.basic (.call 26)],hitWorld w1 25⟩
                ⟨s',f1,[const32 (BitVec.ofNat 32 next.token.length)],w'⟩ := by
              simpa only [rule,space,ite_true,w2] using child
            exact scan_space_repeat env b s1 s' caller f1 w1 w'
              (BitVec.ofNat 32 (X86.appendTokenByte pending token).length) (extendedByte pending)
              (BitVec.ofNat 32 next.token.length) childActs inst1 state1.funcs length1 old1
              (by rw [scanner_byte_nat]; exact space) child'
          · have child' : BrowserRun b childActs
                ⟨s1,f1,[const32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length),.basic (.call 26)],hitWorld w1 26⟩
                ⟨s',f1,[const32 (BitVec.ofNat 32 next.token.length)],w'⟩ := by
              simpa only [rule,space,ite_false,w2] using child
            have nonspace : 32<(extendedByte pending).toNat := by rw [scanner_byte_nat]; omega
            have long : scanContinue (extendedByte pending) (extendedByte (X86.normalizeEchoByte key.ascii))=true := by
              rcases sourceConditions with space' | long
              · rw [scanner_byte_nat] at space'; contradiction
              · exact long
            exact scan_long_repeat env b s1 s' caller f1 w1 w'
              (BitVec.ofNat 32 (X86.appendTokenByte pending token).length) (extendedByte pending)
              (extendedByte (X86.normalizeEchoByte key.ascii)) (BitVec.ofNat 32 next.token.length) childActs
              inst1 state1.funcs length1 old1 key1 nonspace long child'
        obtain ⟨suffixActs,suffixRun⟩:=suffix
        have fullEffects := (effects1.trans (ScanEffects.hit w1 rule)).trans effects'
        have fuelEq : fuel-1-next.consumed=fuel-(next.consumed+1) := by omega
        rw [fuelEq,scan_steps_succ] at state'
        refine ⟨prefixActs++suffixActs,s',m',w',browser_run_trans prefixRun suffixRun,state',memory',stored',?_,?_,?_,?_⟩
        · simpa only [List.take_succ_cons,List.singleton_append] using fullEffects
        · exact (ScanPreserves.prepared bounds m token pending memory fits).trans frame'
        · exact (scan_next_store_frame env s m fuel bounds.scratch steps cache pending token key).trans storeFrame'
        · exact Nat.le_trans (scan_prepared_length_mono bounds m token pending memory fits) growth'
    · rw [X86.scan_token_stop pending token key rest more] at source
      have same:=Option.some.inj source
      cases same
      obtain ⟨nonspace,stop⟩:=scanner_stop_conditions pending (X86.normalizeEchoByte key.ascii) more
      have positiveToken : 0<(X86.appendTokenByte pending token).length := by
        have notSpace : ¬pending.toNat≤32 := by rw [scanner_byte_nat] at nonspace; omega
        simp only [X86.appendTokenByte,notSpace,ite_false,List.length_append,List.length_cons,List.length_nil]
        omega
      have tokenFits : (X86.appendTokenByte pending token).length≤bounds.maxToken := by omega
      obtain ⟨suffixActs,suffixRun⟩:=scan_terminal_suffix env.toReadKeyRuntime b s1 caller f1 w1
        (BitVec.ofNat 32 (X86.appendTokenByte pending token).length) (extendedByte pending)
        (extendedByte (X86.normalizeEchoByte key.ascii)) inst1 state1.funcs length1 old1 key1
        (scan_token_length_nonzero bounds _ positiveToken tokenFits) nonspace stop
      have fullEffects:=effects1.trans (ScanEffects.hit w1 27)
      refine ⟨prefixActs++suffixActs,s1,m1,hitWorld w1 27,browser_run_trans prefixRun suffixRun,?_,memory1,stored1,?_,ScanPreserves.prepared bounds m token pending memory fits,scan_next_store_frame env s m fuel bounds.scratch steps cache pending token key,scan_prepared_length_mono bounds m token pending memory fits⟩
      · simpa only [BitVec.ofNat_eq_ofNat] using state1
      · simpa only [List.take,List.singleton_append,List.append_nil] using fullEffects

end SectorLisp.WasmBridge.ColdScanner
#print axioms SectorLisp.WasmBridge.ColdScanner.precise_scan_correct
