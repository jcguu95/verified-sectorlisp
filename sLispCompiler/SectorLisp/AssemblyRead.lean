import SectorLisp.AssemblyEval
import SectorLisp.X86.TokenScanTailSemantics
import SectorLisp.X86.InternSemantics

namespace SectorLisp.AssemblyReader

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The BIOS page/color are explicit parameters. A later machine refinement
must show that the actual BX bytes supply these requests at every echo. -/
structure ReaderContext where
  page : Byte
  color : Byte

/-- The keyboard queue has one authority: eval.world. The ordered symbol
records and their byte frontier are separate from the four-byte cons heap.
Atomic fields remain partial; reading a name does not invent its CAR/CDR. -/
structure ReaderState where
  eval : AssemblyLisp.EvalState
  records : List (Nat × List Byte)
  finish : Nat
  pending : Byte

def keyRequests (context : ReaderContext) (key : BiosKey) : List TeletypeRequest :=
  if key.ascii = BitVec.ofNat 8 13 then
    [⟨BitVec.ofNat 8 13,context.page,context.color⟩,
     ⟨BitVec.ofNat 8 10,context.page,context.color⟩]
  else [⟨key.ascii,context.page,context.color⟩]

def keyEvents (context : ReaderContext) (key : BiosKey) : List BiosEvent :=
  .keyboard key :: (keyRequests context key).map BiosEvent.teletype

def scanRequests (context : ReaderContext) (st : ReaderState)
    (result : TokenScanResult) : List TeletypeRequest :=
  (st.eval.world.keys.take result.consumed).flatMap (keyRequests context)

def scanEvents (context : ReaderContext) (st : ReaderState)
    (result : TokenScanResult) : List BiosEvent :=
  (st.eval.world.keys.take result.consumed).flatMap (keyEvents context)

/-- Echo includes the final consumed lookahead key. Cache stores its original
BIOS word; pending stores its normalized ASCII. Neither is the output token. -/
def scanState (context : ReaderContext) (st : ReaderState)
    (result : TokenScanResult) : ReaderState :=
  {st with
    eval := {st.eval with
      cache := result.cache.word
      world := ⟨result.remaining,st.eval.world.teletype ++ scanRequests context st result⟩}
    pending := result.pending}

/-- Intern changes the raw BP cache to token length plus its NUL terminator.
The old typed atomic-field domain is preserved, rather than extended by fiat. -/
def internState (st : ReaderState) (token : List Byte) : ReaderState :=
  let named := internName token st.records st.finish
  {st with
    eval := {st.eval with cache := BitVec.ofNat 16 (token.length+1)}
    records := named.records
    finish := named.finish}

def allocState (st : ReaderState) (head tail : Ptr) : ReaderState :=
  {st with eval := AssemblyLisp.alloc st.eval head tail}

mutual
  /-- Finite successful READ semantics. Machine resources and BIOS ABI are
  refinement obligations; they are not premises choosing a semantic result. -/
  inductive Read (context : ReaderContext) :
      ReaderState → ReaderState → Ptr → List BiosEvent → Prop where
    | token {st result out value events} :
        scanToken st.pending [] st.eval.world.keys = some result →
        ReadObject context result.token (scanState context st result) out value events →
        Read context st out value (scanEvents context st result ++ events)

  /-- GetObject receives the already scanned token. Only '(' begins a list;
  ')' at this entry is an ordinary interned name, as in the fixed assembly. -/
  inductive ReadObject (context : ReaderContext) :
      List Byte → ReaderState → ReaderState → Ptr → List BiosEvent → Prop where
    | atom {st token} : token ≠ [BitVec.ofNat 8 40] → token ≠ [] →
        ReadObject context token st (internState st token)
          (.atom (internName token st.records st.finish).symbol) []
    | list {st out value events} : ReadList context st out value events →
        ReadObject context [BitVec.ofNat 8 40] st out value events

  /-- GetList scans before its close test, reads the head without rescanning,
  recursively reads the tail, and allocates the cons after both reads.
  The model specifies proper lists; '.' has no special dotted-pair rule. -/
  inductive ReadList (context : ReaderContext) :
      ReaderState → ReaderState → Ptr → List BiosEvent → Prop where
    | nil {st result} :
        scanToken st.pending [] st.eval.world.keys = some result →
        result.token = [BitVec.ofNat 8 41] →
        ReadList context st (scanState context st result) (.atom 0)
          (scanEvents context st result)
    | cons {st result headState tailState head tail headEvents tailEvents} :
        scanToken st.pending [] st.eval.world.keys = some result →
        result.token ≠ [BitVec.ofNat 8 41] →
        ReadObject context result.token (scanState context st result)
          headState head headEvents →
        ReadList context headState tailState tail tailEvents →
        ReadList context st (allocState tailState head tail)
          (.cell tailState.eval.data.next)
          (scanEvents context st result ++ headEvents ++ tailEvents)
end

/-- Queue consumption is the suffix computed by the scanner, with strictly
positive bounded progress. No second queue is silently synchronized. -/
theorem scan_state_queue {context : ReaderContext} {st : ReaderState}
    {result : TokenScanResult}
    (observed : scanToken st.pending [] st.eval.world.keys = some result) :
    1 ≤ result.consumed ∧ result.consumed ≤ st.eval.world.keys.length ∧
      (scanState context st result).eval.world.keys =
        st.eval.world.keys.drop result.consumed := by
  simpa only [scanState] using scan_token_consumed observed

theorem scan_state_frame (context : ReaderContext) (st : ReaderState)
    (result : TokenScanResult) :
    (scanState context st result).eval.data = st.eval.data ∧
    (scanState context st result).eval.atomicFields = st.eval.atomicFields ∧
    (scanState context st result).records = st.records ∧
    (scanState context st result).finish = st.finish := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Intern's semantic result retains the actual first-match name-table rule,
including duplicate old spellings, while changing no heap or BIOS world. -/
theorem intern_state_result (st : ReaderState) (token : List Byte) :
    firstInitialName token (internState st token).records =
      some (internName token st.records st.finish).symbol ∧
    (internState st token).eval.data = st.eval.data ∧
    (internState st token).eval.atomicFields = st.eval.atomicFields ∧
    (internState st token).eval.world = st.eval.world ∧
    (internState st token).pending = st.pending := by
  exact ⟨intern_name_first_match token st.records st.finish,rfl,rfl,rfl,rfl⟩

/-- Non-opening GetObject derivations have one exact result and no BIOS
interaction; a purported list derivation cannot bypass the token test. -/
theorem read_object_atom_exact {context : ReaderContext} {token : List Byte}
    {st out : ReaderState} {value : Ptr} {events : List BiosEvent}
    (opening : token ≠ [BitVec.ofNat 8 40])
    (run : ReadObject context token st out value events) :
    out = internState st token ∧
    value = .atom (internName token st.records st.finish).symbol ∧ events = [] := by
  cases run with
  | atom different nonempty => exact ⟨rfl,rfl,rfl⟩
  | list parsed => exact False.elim (opening rfl)

/-- A NIL list result forces the close branch and its exact scanned state.
A cons allocation cannot masquerade as NIL, even when its children are NIL. -/
theorem read_list_nil_exact {context : ReaderContext} {st out : ReaderState}
    {events : List BiosEvent} (run : ReadList context st out (.atom 0) events) :
    ∃ result : TokenScanResult,
      scanToken st.pending [] st.eval.world.keys = some result ∧
      result.token = [BitVec.ofNat 8 41] ∧
      out = scanState context st result ∧ events = scanEvents context st result := by
  cases run with
  | nil observed closing => exact ⟨_,observed,closing,rfl,rfl⟩

theorem read_list_nil_heap_frame {context : ReaderContext} {st out : ReaderState}
    {events : List BiosEvent} (run : ReadList context st out (.atom 0) events) :
    out.eval.data = st.eval.data := by
  obtain ⟨result,observed,closing,same,trace⟩ := read_list_nil_exact run
  rw [same]
  rfl

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.scan_state_queue
#print axioms SectorLisp.AssemblyReader.scan_state_frame
#print axioms SectorLisp.AssemblyReader.intern_state_result
#print axioms SectorLisp.AssemblyReader.read_object_atom_exact
#print axioms SectorLisp.AssemblyReader.read_list_nil_exact
#print axioms SectorLisp.AssemblyReader.read_list_nil_heap_frame
