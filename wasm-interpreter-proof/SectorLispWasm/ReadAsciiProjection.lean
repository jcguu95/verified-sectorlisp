import SectorLispWasm.InitialBuiltins
import SectorLispWasm.ReadCost
import SectorLispWasm.ScanNames
import SectorLispWasm.InitialSource
import SectorLispWasm.ReadValueResetCorrect

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace SectorLisp.WasmBridge.ReadAsciiProjection
open Wasm

def ascii (bytes : List X86.Byte) : Prop := InitialBuiltins.asciiName bytes = true
def records (source : List (Nat × List X86.Byte)) := source.filter (fun e => InitialBuiltins.asciiName e.2)
def project (st : AssemblyReader.ReaderState) : AssemblyReader.ReaderState :=
  {st with records := records st.records}
def valid (st : AssemblyReader.ReaderState) : Prop :=
  st.pending.toNat < 128 ∧ ∀ key ∈ st.eval.world.keys, key.ascii.toNat < 128

theorem ascii_iff (bytes : List X86.Byte) : ascii bytes ↔ ∀ byte ∈ bytes, byte.toNat < 128 := by
  simp [ascii, InitialBuiltins.asciiName, List.all_eq_true]

theorem ascii_append (pending : X86.Byte) (token : List X86.Byte)
    (hp : pending.toNat < 128) (ht : ascii token) : ascii (X86.appendTokenByte pending token) := by
  rw [ascii_iff] at ht ⊢
  by_cases space : pending.toNat ≤ 32
  · simpa only [X86.appendTokenByte, ite_eq_left space] using ht
  · simp only [X86.appendTokenByte, ite_eq_right space, List.mem_append, List.mem_singleton]
    intro byte member
    rcases member with old | rfl
    · exact ht byte old
    · exact hp

theorem normalized_ascii (byte : X86.Byte) (h : byte.toNat < 128) :
    (X86.normalizeEchoByte byte).toNat < 128 := by
  unfold X86.normalizeEchoByte
  split
  · decide
  · exact h

/-- Every successful scanner result preserves ASCII, including its pending lookahead. -/
theorem scan_ascii (pending : X86.Byte) (token : List X86.Byte) (keys : List X86.BiosKey)
    (result : X86.TokenScanResult) (hp : pending.toNat < 128) (ht : ascii token)
    (hk : ∀ key ∈ keys, key.ascii.toNat < 128)
    (observed : X86.scanToken pending token keys = some result) :
    ascii result.token ∧ result.pending.toNat < 128 ∧
      ∀ key ∈ result.remaining, key.ascii.toNat < 128 := by
  induction keys generalizing pending token result with
  | nil => simp [X86.scanToken] at observed
  | cons key rest ih =>
    have next := normalized_ascii key.ascii (hk key (by simp))
    have appended := ascii_append pending token hp ht
    have tailKeys : ∀ k ∈ rest, k.ascii.toNat < 128 := fun k h => hk k (List.mem_cons_of_mem _ h)
    by_cases more : X86.tokenDecisionTarget pending (X86.normalizeEchoByte key.ascii) = 88
    · rw [X86.scan_token_more pending token key rest more] at observed
      cases tail : X86.scanToken (X86.normalizeEchoByte key.ascii) (X86.appendTokenByte pending token) rest with
      | none => simp [tail] at observed
      | some out =>
        have same : {out with consumed := out.consumed+1} = result := by simpa [tail] using observed
        cases same
        exact ih _ _ out next appended tailKeys tail
    · rw [X86.scan_token_stop pending token key rest more] at observed
      cases Option.some.inj observed
      exact ⟨appended,next,tailKeys⟩

theorem lookup (token : List X86.Byte) (ht : ascii token) (source : List (Nat × List X86.Byte)) :
    X86.firstInitialName token (records source) = X86.firstInitialName token source :=
  InitialBuiltins.lookup_ascii_filter token ht source

/-- Projection commutes with both existing-name and newly allocated-name interning. -/
theorem intern (st : AssemblyReader.ReaderState) (token : List X86.Byte) (ht : ascii token) :
    project (AssemblyReader.internState st token) = AssemblyReader.internState (project st) token ∧
    (X86.internName token st.records st.finish).symbol =
      (X86.internName token (project st).records st.finish).symbol := by
  have same := lookup token ht st.records
  cases found : X86.firstInitialName token st.records with
  | some symbol =>
    simp only [project, AssemblyReader.internState, X86.internName, found, same]
    exact ⟨trivial,trivial⟩
  | none =>
    simp only [project, AssemblyReader.internState, X86.internName, found, same]
    simp only [records, List.filter_append, List.filter_cons, List.filter_nil, show InitialBuiltins.asciiName token = true from ht, ite_true]
    exact ⟨trivial,trivial⟩

theorem scan (context : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (result : X86.TokenScanResult) :
    project (AssemblyReader.scanState context st result) = AssemblyReader.scanState context (project st) result := rfl

theorem alloc (st : AssemblyReader.ReaderState) (head tail : Ptr) :
    project (AssemblyReader.allocState st head tail) = AssemblyReader.allocState (project st) head tail := rfl

theorem scan_valid {context : AssemblyReader.ReaderContext} {st : AssemblyReader.ReaderState}
    {result : X86.TokenScanResult} (hv : valid st)
    (observed : X86.scanToken st.pending [] st.eval.world.keys = some result) :
    ascii result.token ∧ valid (AssemblyReader.scanState context st result) := by
  exact scan_ascii st.pending [] st.eval.world.keys result hv.1 (by rfl) hv.2 observed

/-- Every arbitrary appended ASCII dynamic record is retained, in its original order. -/
theorem initial_extension (dynamic : List (Nat × List X86.Byte))
    (hd : ∀ e ∈ dynamic, ascii e.2) :
    records (InitialBuiltins.originalRecords ++ dynamic) = InitialBuiltins.records ++ dynamic := by
  have kept : records dynamic = dynamic := by
    apply List.filter_eq_self.mpr
    exact hd
  change (InitialBuiltins.originalRecords ++ dynamic).filter (fun e => InitialBuiltins.asciiName e.2) = _
  rw [List.filter_append, InitialBuiltins.original_ascii_records]
  exact congrArg (InitialBuiltins.records ++ ·) kept


def ReadDuty (ctx : AssemblyReader.ReaderContext) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  valid st → ReadCost ctx (project st) (project out) value events cost ∧ valid out

def ObjectDuty (ctx : AssemblyReader.ReaderContext) (token : List X86.Byte) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ascii token → valid st → ReadObjectCost ctx token (project st) (project out) value events cost ∧ valid out

def ListDuty (ctx : AssemblyReader.ReaderContext) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  valid st → ReadListCost ctx (project st) (project out) value events cost ∧ valid out

private theorem token_case (ctx : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult) (out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (parsed : X86.scanToken st.pending [] st.eval.world.keys = some result)
    (ih : ObjectDuty ctx result.token (AssemblyReader.scanState ctx st result) out value events cost) :
    ReadDuty ctx st out value (AssemblyReader.scanEvents ctx st result ++ events) (result.consumed+cost) := by
  intro hv
  obtain ⟨token, scanState⟩ := scan_valid (context := ctx) hv parsed
  obtain ⟨child, final⟩ := ih token scanState
  exact ⟨.token parsed (by simpa only [scan] using child),final⟩

private theorem atom_case (ctx : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (token : List X86.Byte) (opening : token ≠ [BitVec.ofNat 8 40]) (nonempty : token ≠ []) :
    ObjectDuty ctx token st (AssemblyReader.internState st token)
      (.atom (X86.internName token st.records st.finish).symbol) [] 1 := by
  intro ht hv
  obtain ⟨state, symbol⟩ := intern st token ht
  refine ⟨?_,hv⟩
  rw [state,symbol]
  exact .atom opening nonempty

private theorem nil_case (ctx : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (result : X86.TokenScanResult)
    (parsed : X86.scanToken st.pending [] st.eval.world.keys = some result)
    (closing : result.token = [BitVec.ofNat 8 41]) :
    ListDuty ctx st (AssemblyReader.scanState ctx st result) (.atom 0)
      (AssemblyReader.scanEvents ctx st result) (1+result.consumed) := by
  intro hv
  exact ⟨by rw [scan]; exact .nil parsed closing, (scan_valid (context := ctx) hv parsed).2⟩

private theorem cons_case (ctx : AssemblyReader.ReaderContext) (st : AssemblyReader.ReaderState)
    (result : X86.TokenScanResult) (headState tailState : AssemblyReader.ReaderState) (head tail : Ptr)
    (headEvents tailEvents : List X86.BiosEvent) (headCost tailCost : Nat)
    (parsed : X86.scanToken st.pending [] st.eval.world.keys = some result)
    (closing : result.token ≠ [BitVec.ofNat 8 41])
    (ihHead : ObjectDuty ctx result.token (AssemblyReader.scanState ctx st result) headState head headEvents headCost)
    (ihTail : ListDuty ctx headState tailState tail tailEvents tailCost) :
    ListDuty ctx st (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents ctx st result ++ headEvents ++ tailEvents) (2+result.consumed+headCost+tailCost) := by
  intro hv
  obtain ⟨token, scanned⟩ := scan_valid (context := ctx) hv parsed
  obtain ⟨headRun, headValid⟩ := ihHead token scanned
  obtain ⟨tailRun, tailValid⟩ := ihTail headValid
  refine ⟨?_,tailValid⟩
  rw [alloc]
  exact .cons parsed closing (by simpa only [scan] using headRun) tailRun

/-- Every finite original ReadCost derivation projects with identical result, ticks and ordered I/O.
The input ASCII invariant is explicit and preserved through all recursive children. -/
theorem read_cost (ctx : AssemblyReader.ReaderContext) 
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost ctx st out value events cost) :
    ReadDuty ctx st out value events cost := by
  refine ReadCost.rec
    (motive_1 := fun st out value events cost _ => ReadDuty ctx st out value events cost)
    (motive_2 := fun token st out value events cost _ => ObjectDuty ctx token st out value events cost)
    (motive_3 := fun st out value events cost _ => ListDuty ctx st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    exact token_case ctx st result out value events cost parsed ih
  · intro st token opening nonempty
    exact atom_case ctx st token opening nonempty
  · intro st out value events cost child ih
    intro _ hv
    obtain ⟨run,final⟩ := ih hv
    exact ⟨.opening run,final⟩
  · intro st result parsed closing
    exact nil_case ctx st result parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact cons_case ctx st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing ihHead ihTail

/-- Every finite original ReadObjectCost derivation projects with identical result, ticks and ordered I/O.
The input ASCII invariant is explicit and preserved through all recursive children. -/
theorem object_cost (ctx : AssemblyReader.ReaderContext) {token : List X86.Byte} 
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadObjectCost ctx token st out value events cost) :
    ObjectDuty ctx token st out value events cost := by
  refine ReadObjectCost.rec
    (motive_1 := fun st out value events cost _ => ReadDuty ctx st out value events cost)
    (motive_2 := fun token st out value events cost _ => ObjectDuty ctx token st out value events cost)
    (motive_3 := fun st out value events cost _ => ListDuty ctx st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    exact token_case ctx st result out value events cost parsed ih
  · intro st token opening nonempty
    exact atom_case ctx st token opening nonempty
  · intro st out value events cost child ih
    intro _ hv
    obtain ⟨run,final⟩ := ih hv
    exact ⟨.opening run,final⟩
  · intro st result parsed closing
    exact nil_case ctx st result parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact cons_case ctx st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing ihHead ihTail

/-- Every finite original ReadListCost derivation projects with identical result, ticks and ordered I/O.
The input ASCII invariant is explicit and preserved through all recursive children. -/
theorem list_cost (ctx : AssemblyReader.ReaderContext) 
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadListCost ctx st out value events cost) :
    ListDuty ctx st out value events cost := by
  refine ReadListCost.rec
    (motive_1 := fun st out value events cost _ => ReadDuty ctx st out value events cost)
    (motive_2 := fun token st out value events cost _ => ObjectDuty ctx token st out value events cost)
    (motive_3 := fun st out value events cost _ => ListDuty ctx st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    exact token_case ctx st result out value events cost parsed ih
  · intro st token opening nonempty
    exact atom_case ctx st token opening nonempty
  · intro st out value events cost child ih
    intro _ hv
    obtain ⟨run,final⟩ := ih hv
    exact ⟨.opening run,final⟩
  · intro st result parsed closing
    exact nil_case ctx st result parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact cons_case ctx st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing ihHead ihTail

/-- The original initial reader projects to the actual twelve-record table, retaining
its independent original EvalState and frontier. -/
theorem initial_reader (world : X86.BiosWorld) :
    project (InitialSource.reader world) =
      ⟨InitialSource.state world,InitialBuiltins.records,478,0⟩ := by
  unfold project InitialSource.reader
  have h := initial_extension [] (by simp)
  simpa only [List.append_nil] using congrArg (fun rs =>
    (⟨InitialSource.state world,rs,478,0⟩ : AssemblyReader.ReaderState)) h

/-- The initial pending byte is zero; only the actual input queue needs ASCII. -/
theorem initial_valid (world : X86.BiosWorld)
    (keys : ∀ key ∈ world.keys, key.ascii.toNat < 128) : valid (InitialSource.reader world) :=
  ⟨by change (0 : X86.Byte).toNat < 128; decide, keys⟩

/-- Projection retains the raw-cache reset performed at native31 entry. -/
theorem raw (st : AssemblyReader.ReaderState) : project (readRawState st) = readRawState (project st) := rfl

/-- Projection applies to the original finite specification without a cost certificate input. -/
theorem read (ctx : AssemblyReader.ReaderContext) 
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read ctx st out value events) (hv : valid st) :
    AssemblyReader.Read ctx (project st) (project out) value events ∧ valid out := by
  obtain ⟨cost,certificate⟩ := read_cost_exists ctx source
  obtain ⟨projected,final⟩ := read_cost ctx certificate hv
  exact ⟨read_cost_erases ctx projected,final⟩

/-- Projection applies to the original finite specification without a cost certificate input. -/
theorem object (ctx : AssemblyReader.ReaderContext) {token : List X86.Byte} 
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadObject ctx token st out value events) (ht : ascii token) (hv : valid st) :
    AssemblyReader.ReadObject ctx token (project st) (project out) value events ∧ valid out := by
  obtain ⟨cost,certificate⟩ := read_object_cost_exists ctx source
  obtain ⟨projected,final⟩ := object_cost ctx certificate ht hv
  exact ⟨read_object_cost_erases ctx projected,final⟩

/-- Projection applies to the original finite specification without a cost certificate input. -/
theorem list (ctx : AssemblyReader.ReaderContext) 
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadList ctx st out value events) (hv : valid st) :
    AssemblyReader.ReadList ctx (project st) (project out) value events ∧ valid out := by
  obtain ⟨cost,certificate⟩ := read_list_cost_exists ctx source
  obtain ⟨projected,final⟩ := list_cost ctx certificate hv
  exact ⟨read_list_cost_erases ctx projected,final⟩

/-- Actual scanner/object execution for the original source name table, through the
proved projection. Current machine resources/representation remain explicit; no
successful future execution or per-node source certificate is supplied. -/
theorem body_execution (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext st out value events cost) (hv : valid st)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte))
    (inputs : ReaderInputs env bounds (project st) (project out) cost s caller m w fuel steps dynamic) :
    ReaderResult env bounds b (project st) (project out) value events cost
      (toEList [.const (.int32 0),.call 26,.call 29]) s caller m w fuel steps :=
  read_value_body_cost_simulation env bounds b (read_cost _ source hv).1
    s caller m w fuel steps dynamic inputs

end SectorLisp.WasmBridge.ReadAsciiProjection

#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.ascii_iff
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.ascii_append
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.normalized_ascii
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.scan_ascii
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.lookup
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.intern
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.scan
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.alloc
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.scan_valid
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.initial_extension
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.read_cost
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.object_cost
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.list_cost
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.initial_reader
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.read
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.object
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.list
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.body_execution

#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.initial_valid
#print axioms SectorLisp.WasmBridge.ReadAsciiProjection.raw
