import SectorLispWasm.RepairedOriginalReadWords

namespace SectorLisp.WasmBridge.OriginalReadCompose
open X86 AssemblyReader

/-- The exact source effect of consuming one key while the lexer repeats
    from a whitespace pending byte. It changes no heap, fields or name table. -/
def advance (context : ReaderContext) (st : ReaderState) (key : BiosKey)
    (remaining : List BiosKey) : ReaderState :=
  {st with
    eval:={st.eval with
      cache:=key.word
      world:=⟨remaining,st.eval.world.teletype++keyRequests context key⟩}
    pending:=normalizeEchoByte key.ascii}

theorem scan_advance_state (context : ReaderContext) (st : ReaderState)
    (key : BiosKey) (remaining : List BiosKey) (result : TokenScanResult)
    (input : st.eval.world.keys=key::remaining) :
    scanState context st {result with consumed:=result.consumed+1}=
      scanState context (advance context st key remaining) result := by
  simp [scanState,advance,scanRequests,input,List.take_succ_cons,List.append_assoc]

theorem scan_advance_events (context : ReaderContext) (st : ReaderState)
    (key : BiosKey) (remaining : List BiosKey) (result : TokenScanResult)
    (input : st.eval.world.keys=key::remaining) :
    scanEvents context st {result with consumed:=result.consumed+1}=
      keyEvents context key++scanEvents context (advance context st key remaining) result := by
  simp [scanEvents,advance,input,List.take_succ_cons]

/-- Prepending the actual whitespace-repeat key gives an ORIGINAL READ with
    one extra source tick and the exact ordered BIOS prefix. This is a source
    composition theorem; it supplies no future machine execution. -/
theorem read_after_space (context : ReaderContext) (st : ReaderState) (key : BiosKey)
    (remaining : List BiosKey) {out : ReaderState} {pointer : Ptr}
    {events : List BiosEvent} {cost : Nat}
    (space : st.pending.toNat≤32) (input : st.eval.world.keys=key::remaining)
    (child : ReadCost context (advance context st key remaining) out pointer events cost) :
    ReadCost context st out pointer (keyEvents context key++events) (cost+1) := by
  cases child with
  | @token st0 result out0 pointer0 objectEvents objectCost scanned object =>
    have more : tokenDecisionTarget st.pending (normalizeEchoByte key.ascii)=88 := by
      simp [tokenDecisionTarget,space]
    have scan : scanToken st.pending [] st.eval.world.keys=
        some {result with consumed:=result.consumed+1} := by
      rw [input,scan_token_more _ _ _ _ more]
      simp only [appendTokenByte,if_pos space]
      change (scanToken (advance context st key remaining).pending []
        (advance context st key remaining).eval.world.keys).map
          (fun result=>{result with consumed:=result.consumed+1})=_
      rw [scanned]
      rfl
    have source := ReadCost.token scan (by
      rw [scan_advance_state context st key remaining _ input]
      exact object)
    have budget : (result.consumed+1)+objectCost=(result.consumed+objectCost)+1 := by omega
    simpa only [scan_advance_events context st key remaining _ input,List.append_assoc,budget] using source

/-- A genuine original READ head is consumed exactly once by GetList. Its
    original first token must not be the close token; source costs and events
    compose without rescanning the head. -/
theorem list_cons_from_read (context : ReaderContext) {st headState tailState : ReaderState}
    {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {headCost tailCost : Nat}
    (headSource : ReadCost context st headState head headEvents headCost)
    (tailSource : ReadListCost context headState tailState tail tailEvents tailCost)
    (notClosing : ∀ result,scanToken st.pending [] st.eval.world.keys=some result → result.token≠[41]) :
    ReadListCost context st (allocState tailState head tail) (.cell tailState.eval.data.next)
      (headEvents++tailEvents) (2+headCost+tailCost) := by
  cases headSource with
  | token scanned object =>
    have source := ReadListCost.cons scanned (notClosing _ scanned) object tailSource
    simpa only [List.append_assoc,Nat.add_assoc] using source

/-- Closing a list from the actual buffered right parenthesis consumes one
    following BIOS key and gives the ORIGINAL NIL branch at exact cost2. -/
theorem list_close (context : ReaderContext) (st : ReaderState) (key : BiosKey)
    (remaining : List BiosKey) (closing : st.pending=(BitVec.ofNat 8 41))
    (input : st.eval.world.keys=key::remaining) :
    let result : TokenScanResult := ⟨[BitVec.ofNat 8 41],normalizeEchoByte key.ascii,key,remaining,1⟩
    ReadListCost context st (scanState context st result) (.atom 0)
      (scanEvents context st result) 2 := by
  have scan := OriginalReadWords.scan_punctuation st.pending key remaining
    (by rw [closing];decide) (by rw [closing];decide)
  rw [←input] at scan
  exact ReadListCost.nil (st:=st) (by simpa only [closing] using scan) rfl

end SectorLisp.WasmBridge.OriginalReadCompose
#print axioms SectorLisp.WasmBridge.OriginalReadCompose.scan_advance_state
#print axioms SectorLisp.WasmBridge.OriginalReadCompose.scan_advance_events
#print axioms SectorLisp.WasmBridge.OriginalReadCompose.read_after_space
#print axioms SectorLisp.WasmBridge.OriginalReadCompose.list_cons_from_read
#print axioms SectorLisp.WasmBridge.OriginalReadCompose.list_close
