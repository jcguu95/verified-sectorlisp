import SectorLispWasm.ReadCostProperties

namespace SectorLisp.WasmBridge.OriginalReadWords
open X86 AssemblyReader

def key (byte : Byte) : BiosKey := ⟨0,byte⟩

private theorem normalize_ordinary (byte : Byte) (ordinary : 41<byte.toNat) :
    normalizeEchoByte byte=byte := by
  by_cases same : byte=(BitVec.ofNat 8 13)
  · exact False.elim ((by decide : ¬41<(BitVec.ofNat 8 13).toNat) (same ▸ ordinary))
  · simp only [normalizeEchoByte,if_neg same]

/-- A buffered ordinary word followed by a real delimiter is scanned exactly,
    for any suffix and prefix accumulator. The final delimiter is consumed as
    lookahead and retained in both pending and BIOS cache. -/
theorem scan_buffered_word (pending : Byte) (accumulated letters : List Byte)
    (delimiter : Byte) (suffix : List BiosKey) (ordinary : 41<pending.toNat)
    (characters : ∀ byte∈letters,41<byte.toNat) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13)) :
    scanToken pending accumulated (letters.map key++key delimiter::suffix)=
      some ⟨accumulated++pending::letters,delimiter,key delimiter,suffix,letters.length+1⟩ := by
  induction letters generalizing pending accumulated with
  | nil =>
    have stop : tokenDecisionTarget pending (normalizeEchoByte (key delimiter).ascii)≠88 := by
      simp [key,normalizeEchoByte,nonCr,tokenDecisionTarget,
        show ¬pending.toNat≤32 by omega,show ¬pending.toNat≤41 by omega,
        show ¬41<delimiter.toNat by omega]
    rw [show ([]:List Byte).map key++key delimiter::suffix=key delimiter::suffix from rfl,
      scan_token_stop _ _ _ _ stop]
    simp [appendTokenByte,show ¬pending.toNat≤32 by omega,key,normalizeEchoByte,nonCr]
  | cons byte letters ih =>
    have letter : 41<byte.toNat := characters byte (by simp)
    have rest : ∀ other∈letters,41<other.toNat := by
      intro other member
      exact characters other (by simp [member])
    have more : tokenDecisionTarget pending (normalizeEchoByte (key byte).ascii)=88 := by
      rw [show (key byte).ascii=byte from rfl,normalize_ordinary byte letter]
      simp [tokenDecisionTarget,show ¬pending.toNat≤32 by omega,
        show ¬pending.toNat≤41 by omega,letter]
    rw [show (byte::letters).map key++key delimiter::suffix=
      key byte::(letters.map key++key delimiter::suffix) from rfl,
      scan_token_more _ _ _ _ more]
    rw [show (key byte).ascii=byte from rfl,normalize_ordinary byte letter]
    rw [show appendTokenByte pending accumulated=accumulated++[pending] by
      simp [appendTokenByte,show ¬pending.toNat≤32 by omega]]
    rw [ih byte (accumulated++[pending]) letter rest]
    simp [List.append_assoc]

/-- A whitespace pending byte contributes no token character. The complete
    actual word and its delimiter then determine token, queue, pending/cache
    and exact consumed count, without expanding an arbitrary suffix. -/
theorem scan_word (pending : Byte) (word : List Byte) (delimiter : Byte) (suffix : List BiosKey)
    (space : pending.toNat≤32) (nonempty : word≠[])
    (characters : ∀ byte∈word,41<byte.toNat) (closing : delimiter.toNat≤41)
    (nonCr : delimiter≠(BitVec.ofNat 8 13)) :
    scanToken pending [] (word.map key++key delimiter::suffix)=
      some ⟨word,delimiter,key delimiter,suffix,word.length+1⟩ := by
  cases word with
  | nil => exact False.elim (nonempty rfl)
  | cons byte letters =>
    have letter : 41<byte.toNat := characters byte (by simp)
    have rest : ∀ other∈letters,41<other.toNat := by
      intro other member
      exact characters other (by simp [member])
    have more : tokenDecisionTarget pending (normalizeEchoByte (key byte).ascii)=88 := by
      simp [tokenDecisionTarget,space]
    rw [show (byte::letters).map key++key delimiter::suffix=
      key byte::(letters.map key++key delimiter::suffix) from rfl,
      scan_token_more _ _ _ _ more]
    rw [show (key byte).ascii=byte from rfl,normalize_ordinary byte letter]
    rw [show appendTokenByte pending []=[] by simp [appendTokenByte,space]]
    rw [scan_buffered_word byte [] letters delimiter suffix letter rest closing nonCr]
    simp

/-- The original lexer also scans punctuation32<old≤41 as a single token,
    consuming exactly one following key as lookahead. This covers both actual
    list delimiters without imposing assumptions on the following BIOS key. -/
theorem scan_punctuation (pending : Byte) (next : BiosKey) (suffix : List BiosKey)
    (nonspace : 32<pending.toNat) (punctuation : pending.toNat≤41) :
    scanToken pending [] (next::suffix)=
      some ⟨[pending],normalizeEchoByte next.ascii,next,suffix,1⟩ := by
  have stop : tokenDecisionTarget pending (normalizeEchoByte next.ascii)≠88 := by
    simp [tokenDecisionTarget,show ¬pending.toNat≤32 by omega,punctuation]
  rw [scan_token_stop _ _ _ _ stop]
  simp [appendTokenByte,show ¬pending.toNat≤32 by omega]

/-- Construct the ORIGINAL finite READ of an ordinary word from its actual
    input queue, with exact interned symbol, full state, ordered scanner events
    and cost word.length+2. No scanner/reader run is supplied as a premise. -/
theorem read_word (context : ReaderContext) (st : ReaderState) (word : List Byte)
    (delimiter : Byte) (suffix : List BiosKey) (space : st.pending.toNat≤32)
    (nonempty : word≠[]) (characters : ∀ byte∈word,41<byte.toNat)
    (closing : delimiter.toNat≤41) (nonCr : delimiter≠(BitVec.ofNat 8 13))
    (input : st.eval.world.keys=word.map key++key delimiter::suffix) :
    let result : TokenScanResult := ⟨word,delimiter,key delimiter,suffix,word.length+1⟩
    ReadCost context st (internState (scanState context st result) word)
      (.atom (internName word st.records st.finish).symbol)
      (scanEvents context st result) (word.length+2) := by
  have scanned := scan_word st.pending word delimiter suffix space nonempty characters closing nonCr
  rw [←input] at scanned
  have opening : word≠[40] := by
    intro same
    have invalid := characters (40:Byte) (by simp [same])
    exact (by decide : ¬41<(40:Byte).toNat) invalid
  simpa [scanState,Nat.add_assoc] using ReadCost.token scanned
    (ReadObjectCost.atom (context:=context) opening nonempty)

end SectorLisp.WasmBridge.OriginalReadWords
#print axioms SectorLisp.WasmBridge.OriginalReadWords.scan_buffered_word
#print axioms SectorLisp.WasmBridge.OriginalReadWords.scan_word
#print axioms SectorLisp.WasmBridge.OriginalReadWords.scan_punctuation
#print axioms SectorLisp.WasmBridge.OriginalReadWords.read_word
