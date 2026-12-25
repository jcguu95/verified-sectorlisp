import SectorLispWasm.RepairedRecordAtomWidth
import SectorLispWasm.ReadNameExtension

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Record offsets lie strictly below the current name frontier. No uniqueness
or machine execution is included in this source invariant. -/
def RecordOffsetsBelow (records : List (Nat × List X86.Byte)) (finish : Nat) : Prop :=
  ∀ symbol name, (symbol,name)∈records → symbol<finish

private theorem first_name_member {token : List X86.Byte}
    {records : List (Nat × List X86.Byte)} {symbol : Nat}
    (found : X86.firstInitialName token records=some symbol) : (symbol,token)∈records := by
  induction records with
  | nil => simp [X86.firstInitialName] at found
  | cons head rest ih =>
    rcases head with ⟨offset,name⟩
    by_cases same : name=token
    · have chosen : offset=symbol := by
        simpa only [X86.firstInitialName,ite_eq_left same,Option.some.injEq] using found
      simp [chosen,same]
    · exact List.mem_cons_of_mem _ (ih (by
        simpa only [X86.firstInitialName,ite_eq_right same] using found))

theorem intern_offsets (token : List X86.Byte) (records : List (Nat × List X86.Byte))
    (finish : Nat) (valid : RecordOffsetsBelow records finish) :
    RecordOffsetsBelow (X86.internName token records finish).records
      (X86.internName token records finish).finish ∧
    (X86.internName token records finish).symbol<(X86.internName token records finish).finish ∧
    finish≤(X86.internName token records finish).finish := by
  cases found : X86.firstInitialName token records with
  | some symbol =>
    rw [X86.intern_name_existing found]
    exact ⟨valid,valid symbol token (first_name_member found),Nat.le_refl _⟩
  | none =>
    rw [X86.intern_name_new found]
    change RecordOffsetsBelow (records++[(finish,token)]) (finish+token.length+1) ∧
      finish<finish+token.length+1 ∧ finish≤finish+token.length+1
    refine ⟨?_,by omega,by omega⟩
    intro symbol name member
    rcases List.mem_append.mp member with old | fresh
    · have earlier:=valid symbol name old;omega
    · have equal : (symbol,name)=(finish,token) := by simpa using fresh
      cases equal;omega

theorem heap_atom_widths_write {heap : Heap} {index : Nat} {p q : Ptr}
    (valid : HeapAtomWidths heap) (hp : AtomWidth p) (hq : AtomWidth q) :
    HeapAtomWidths (write heap index (p,q)) := by
  intro address u v found
  by_cases equal : address=index
  · subst address
    have same : (p,q)=(u,v) := by simpa [write] using found
    cases same;exact ⟨hp,hq⟩
  · exact valid address u v (by simpa [write,equal] using found)

/-- The final frontier bound is a finite resource condition. Heap atom widths,+name-table offsets and result atom width are conclusions, not certificate inputs. -/
def ReadWidthDuty (st out : AssemblyReader.ReaderState) (value : Ptr) : Prop :=
  st.finish≤out.finish ∧
  (RecordOffsetsBelow st.records st.finish → HeapAtomWidths st.eval.data.heap →
    out.finish≤32768 → RecordOffsetsBelow out.records out.finish ∧
    HeapAtomWidths out.eval.data.heap ∧ AtomWidth value)

private theorem width_atom (st : AssemblyReader.ReaderState) (token : List X86.Byte) :
    ReadWidthDuty st (AssemblyReader.internState st token)
      (.atom (X86.internName token st.records st.finish).symbol) := by
  have order : st.finish≤(AssemblyReader.internState st token).finish := by
    cases found : X86.firstInitialName token st.records with
    | some symbol => simp only [AssemblyReader.internState,X86.intern_name_existing found];omega
    | none => simp only [AssemblyReader.internState,X86.intern_name_new found];omega
  refine ⟨order,?_⟩
  intro records heap limit
  obtain ⟨after,width,order⟩:=intern_offsets token st.records st.finish records
  refine ⟨after,heap,?_⟩
  change (X86.internName token st.records st.finish).symbol<32768
  change (X86.internName token st.records st.finish).finish≤32768 at limit
  omega

private theorem width_nil (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult) :
    ReadWidthDuty st (AssemblyReader.scanState context st result) (.atom 0) := by
  exact ⟨Nat.le_refl _,fun records heap _=>⟨records,heap,by change 0<32768;decide⟩⟩

private theorem width_cons (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (headState tailState : AssemblyReader.ReaderState) (head tail : Ptr)
    (headDuty : ReadWidthDuty (AssemblyReader.scanState context st result) headState head)
    (tailDuty : ReadWidthDuty headState tailState tail) :
    ReadWidthDuty st (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next) := by
  have headOrder : st.finish≤headState.finish:=headDuty.1
  have tailOrder:=tailDuty.1
  refine ⟨Nat.le_trans headOrder tailOrder,?_⟩
  intro records heap limit
  have tailLimit : tailState.finish≤32768:=limit
  obtain ⟨headRecords,headHeap,headWidth⟩:=headDuty.2 records heap (by omega)
  obtain ⟨tailRecords,tailHeap,tailWidth⟩:=tailDuty.2 headRecords headHeap tailLimit
  exact ⟨tailRecords,heap_atom_widths_write tailHeap headWidth tailWidth,True.intro⟩

/-- Every finite original READ derives atom widths through nested objects,
lists, first-match Intern and cons allocation. No child machine oracle is used. -/
theorem read_atom_widths (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) : ReadWidthDuty st out value := by
  refine AssemblyReader.Read.rec
    (motive_1:=fun st out value _ _=>ReadWidthDuty st out value)
    (motive_2:=fun _ st out value _ _=>ReadWidthDuty st out value)
    (motive_3:=fun st out value _ _=>ReadWidthDuty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    exact ih
  · intro st token opening nonempty;exact width_atom st token
  · intro st out value events child ih;exact ih
  · intro st result parsed closing;exact width_nil context st result
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    exact width_cons context st result headState tailState head tail ihHead ihTail

/-- The actual shipped ordered records establish the initial name-offset
invariant, including non-ASCII instruction-byte records and appended LAMBDA. -/
theorem initial_record_offsets (world : X86.BiosWorld) :
    RecordOffsetsBelow (InitialSource.reader world).records (InitialSource.reader world).finish := by
  have checked : InitialBuiltins.originalRecords.all (fun e=>decide (e.1<478))=true := by decide
  intro symbol name member
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (symbol,name) member)

/-- Successful READ from the shipped source state derives every heap atom's
width and its returned atom width under the final finite name-space bound. -/
theorem initialized_read_atom_widths (world : X86.BiosWorld)
    {out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (InitialSource.reader world) out value events)
    (limit : out.finish≤32768) :
    RecordOffsetsBelow out.records out.finish ∧ HeapAtomWidths out.eval.data.heap ∧ AtomWidth value := by
  apply (read_atom_widths browserReaderContext source).2 (initial_record_offsets world) _ limit
  intro index p q found;cases found

/-- Refreshing atomic fields retains the derived READ heap/result widths and
derives concrete field widths from unsigned record half-words. -/
theorem read_fields_atom_widths (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadFields context st out value events)
    (records : RecordOffsetsBelow st.records st.finish) (heap : HeapAtomWidths st.eval.data.heap)
    (limit : out.finish≤32768) :
    RecordOffsetsBelow out.records out.finish ∧ HeapAtomWidths out.eval.data.heap ∧
    AtomWidth value ∧ AtomicFieldWidths out.eval := by
  obtain ⟨parsed,read,rfl⟩:=source
  obtain ⟨names,widths,result⟩:=(read_atom_widths context read).2 records heap limit
  exact ⟨names,widths,result,record_atomic_field_widths parsed⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.intern_offsets
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.heap_atom_widths_write
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.initial_record_offsets
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_read_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_fields_atom_widths
