import SectorLispWasm.ScanEffects

namespace SectorLisp.WasmBridge
open Wasm

theorem scanner_byte_nat (byte : X86.Byte) : (extendedByte byte).toNat=byte.toNat := by
  have bound:=byte.isLt
  simp only [extendedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show byte.toNat<4294967296 by omega)]

/-- Original scanner stop determines both actual terminating machine conditions. -/
theorem scanner_stop_conditions (old key : X86.Byte) (stop : X86.tokenDecisionTarget old key≠88) :
    32<(extendedByte old).toNat ∧ scanContinue (extendedByte old) (extendedByte key)=false := by
  have no : ¬((extendedByte old).toNat≤32 ∨ scanContinue (extendedByte old) (extendedByte key)=true) :=
    fun h=>stop ((scan_source_continuation old key).1 h)
  refine ⟨by omega,?_⟩
  cases h : scanContinue (extendedByte old) (extendedByte key)
  · rfl
  · exact False.elim (no (Or.inr h))

/-- Complete actual terminating scan26 implements the existing scanToken stop rule.
The token, cached raw BIOS word, normalized lookahead, one consumed key, exact echo/events,
original caller return and fuel/count/memory invariant all follow from the constructed path. -/
theorem scan_terminal_refines (env : ScanRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (count fuel pages scratch : Nat) (steps cache : I32) (pending : X86.Byte)
    (token : List X86.Byte) (key : X86.BiosKey) (rest : List X86.BiosKey) (w : HostWorld)
    (state : ScanRuntimeState env count fuel steps cache (extendedByte pending) (BitVec.ofNat 32 scratch) s m)
    (instEq : caller.inst=env.inst) (positive : 0<fuel) (stored : TokenStored m scratch token)
    (whole : lengthMem m=pages*pageSize) (memoryType : m.type.address=.i32) (pagesFit : pages<65536)
    (nowrap : scratch+token.length+1+65535<4294967296)
    (capacity : max pages (ceilingPages (BitVec.ofNat 32 scratch+BitVec.ofNat 32 token.length+1).toNat) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (max pages (ceilingPages (BitVec.ofNat 32 scratch+BitVec.ofNat 32 token.length+1).toNat) ≤ ·)=true)
    (stop : X86.tokenDecisionTarget pending (X86.normalizeEchoByte key.ascii)≠88)
    (found : w.keys[w.position]?=some (extendedByte key.ascii)) (scan : key.scan=0) (ascii : key.ascii.toNat≤127)
    (noMutations : w.mutations=[])
    (outRoom : w.output.length+(AssemblyReader.keyRequests browserReaderContext key).length≤262144)
    (eventRoom : w.events.length+(AssemblyReader.keyEvents browserReaderContext key).length≤524288) :
    ∃ acts s' m' w', BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 token.length),.basic (.call 26)],w⟩
      ⟨s',caller,[const32 (BitVec.ofNat 32 (X86.appendTokenByte pending token).length)],w'⟩ ∧
      ScanRuntimeState env count (fuel-1) (steps+1) (BitVec.ofNat 32 key.word.toNat)
        (extendedByte (X86.normalizeEchoByte key.ascii)) (BitVec.ofNat 32 scratch) s' m' ∧
      TokenStored m' scratch (X86.appendTokenByte pending token) ∧ ScanEffects w w' [key] ∧
      X86.scanToken pending token (key::rest)=
        some ⟨X86.appendTokenByte pending token,X86.normalizeEchoByte key.ascii,key,rest,1⟩ := by
  obtain ⟨nonspace,stopWord⟩:=scanner_stop_conditions pending (X86.normalizeEchoByte key.ascii) stop
  have pendingNotSpace : ¬pending.toNat≤32 := by rw [scanner_byte_nat] at nonspace; omega
  have scratchNat : (BitVec.ofNat 32 scratch).toNat=scratch := Nat.mod_eq_of_lt (by omega)
  have lengthNat : (BitVec.ofNat 32 token.length).toNat=token.length := Nat.mod_eq_of_lt (by omega)
  have lengthWord : BitVec.ofNat 32 token.length+1=BitVec.ofNat 32 (token.length+1) := by
    change BitVec.ofNat 32 token.length+BitVec.ofNat 32 1=_
    rw [←BitVec.ofNat_add]
  have nonzero : BitVec.ofNat 32 token.length+1≠0 := by
    rw [lengthWord]
    intro zero
    have equal:=congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at equal
    change (token.length+1)%4294967296=0 at equal
    omega
  have outputLength : (characterBytes (extendedByte key.ascii)).length=
      (AssemblyReader.keyRequests browserReaderContext key).length := by
    rw [read_key_request_bytes,List.length_map]
  obtain ⟨acts,run,finalState⟩:=scan_terminal_correct env b s caller m count fuel pages steps cache
    (extendedByte pending) (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte key.ascii) w
    state instEq positive whole memoryType pagesFit
    (by rw [scratchNat,lengthNat]; exact nowrap) capacity maximum nonspace nonzero
    (by rw [read_key_normalized_byte]; exact stopWord) found (by rw [scanner_byte_nat]; exact ascii)
    noMutations (by rw [outputLength]; exact outRoom)
    (by rw [outputLength]; simp only [AssemblyReader.keyEvents,List.length_cons,List.length_map] at eventRoom; omega)
  have effects := (ScanEffects.key w key scan).trans (ScanEffects.hit (readKeyWorld w (extendedByte key.ascii)) 27)
  have tokenStored:=scratch_append_token m scratch token pending pages stored whole nowrap
  refine ⟨acts,
    scanTerminalStore env s m fuel steps cache (extendedByte pending) (BitVec.ofNat 32 scratch)
      (BitVec.ofNat 32 token.length) (extendedByte key.ascii),
    scratchAppendMemory m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte pending),
    hitWorld (readKeyWorld w (extendedByte key.ascii)) 27,
    ?_,?_,?_,?_,X86.scan_token_stop pending token key rest stop⟩
  · simpa only [X86.appendTokenByte,pendingNotSpace,ite_false,List.length_append,List.length_cons,List.length_nil,lengthWord] using run
  · simpa only [read_key_cache_word key scan,read_key_normalized_byte] using finalState
  · simpa only [X86.appendTokenByte,pendingNotSpace,ite_false] using tokenStored
  · simpa only [List.append_nil] using effects

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scanner_byte_nat
#print axioms SectorLisp.WasmBridge.scanner_stop_conditions
#print axioms SectorLisp.WasmBridge.scan_terminal_refines
