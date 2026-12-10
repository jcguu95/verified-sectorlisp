import SectorLisp.AssemblyRead

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Reader interning only appends records, retaining every original record in
its original order. The byte frontier is monotone; heap allocation and scanning
do not change the table. This is a semantic consequence, not an admission rule. -/
def ReaderNameFrame (st out : ReaderState) : Prop :=
  st.finish≤out.finish ∧ ∃ added : List (Nat × List X86.Byte), out.records=st.records++added

theorem reader_name_frame_same {st out : ReaderState}
    (records : out.records=st.records) (finish : out.finish=st.finish) : ReaderNameFrame st out := by
  refine ⟨?_,⟨[],?_⟩⟩
  · simpa only [finish] using (Nat.le_refl st.finish)
  · simpa only [List.append_nil] using records

theorem reader_name_frame_trans {st middle out : ReaderState}
    (first : ReaderNameFrame st middle) (second : ReaderNameFrame middle out) : ReaderNameFrame st out := by
  obtain ⟨firstAdded,firstRecords⟩ := first.2
  obtain ⟨secondAdded,secondRecords⟩ := second.2
  refine ⟨Nat.le_trans first.1 second.1,⟨firstAdded++secondAdded,?_⟩⟩
  rw [secondRecords,firstRecords,List.append_assoc]

/-- Existing names preserve the table/frontier; a missing spelling appends
one record and advances by its byte length plus its NUL terminator. -/
theorem reader_name_frame_intern (st : ReaderState) (token : List X86.Byte) :
    ReaderNameFrame st (internState st token) := by
  cases X86.intern_name_table_cases token st.records st.finish with
  | inl existing =>
    refine ⟨?_,⟨[],?_⟩⟩
    · simpa only [internState,existing.2] using (Nat.le_refl st.finish)
    · simpa only [internState,List.append_nil] using existing.1
  | inr appended =>
    refine ⟨?_,⟨[(st.finish,token)],?_⟩⟩
    · change st.finish≤(X86.internName token st.records st.finish).finish
      rw [appended.2.1]
      omega
    · simpa only [internState] using appended.1

macro "reader_name_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH
    exact reader_name_frame_trans (reader_name_frame_same rfl rfl) objectIH
  next =>
    intro st token different nonempty
    exact reader_name_frame_intern st token
  next =>
    intro st out value events listRun listIH
    exact listIH
  next =>
    intro st result observed closing
    exact reader_name_frame_same rfl rfl
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH
    exact reader_name_frame_trans
      (reader_name_frame_trans (reader_name_frame_trans (reader_name_frame_same rfl rfl) headIH) tailIH)
      (reader_name_frame_same rfl rfl)
))

theorem read_name_frame {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : Read context st out value events) : ReaderNameFrame st out := by
  refine Read.rec
    (motive_1 := fun st out value events _ => ReaderNameFrame st out)
    (motive_2 := fun token st out value events _ => ReaderNameFrame st out)
    (motive_3 := fun st out value events _ => ReaderNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_name_branches

theorem read_object_name_frame {context : ReaderContext} {token : List X86.Byte}
    {st out : ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (run : ReadObject context token st out value events) : ReaderNameFrame st out := by
  refine ReadObject.rec
    (motive_1 := fun st out value events _ => ReaderNameFrame st out)
    (motive_2 := fun token st out value events _ => ReaderNameFrame st out)
    (motive_3 := fun st out value events _ => ReaderNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_name_branches

theorem read_list_name_frame {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : ReadList context st out value events) : ReaderNameFrame st out := by
  refine ReadList.rec
    (motive_1 := fun st out value events _ => ReaderNameFrame st out)
    (motive_2 := fun token st out value events _ => ReaderNameFrame st out)
    (motive_3 := fun st out value events _ => ReaderNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_name_branches

/-- A bound on the computed final table implies the corresponding bound
before the tail starts; this derives the intermediate table resource from the
whole semantic read's budget rather than assuming the machine preserved size. -/
theorem read_list_initial_name_bound {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {limit : Nat}
    (run : ReadList context st out value events) (bound : out.finish<limit) : st.finish<limit :=
  Nat.lt_of_le_of_lt (read_list_name_frame run).1 bound

theorem read_object_initial_name_bound {context : ReaderContext} {token : List X86.Byte}
    {st out : ReaderState} {value : Ptr} {events : List X86.BiosEvent} {limit : Nat}
    (run : ReadObject context token st out value events) (bound : out.finish<limit) : st.finish<limit :=
  Nat.lt_of_le_of_lt (read_object_name_frame run).1 bound

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_name_frame_same
#print axioms SectorLisp.AssemblyReader.reader_name_frame_trans
#print axioms SectorLisp.AssemblyReader.reader_name_frame_intern
#print axioms SectorLisp.AssemblyReader.read_name_frame
#print axioms SectorLisp.AssemblyReader.read_object_name_frame
#print axioms SectorLisp.AssemblyReader.read_list_name_frame
#print axioms SectorLisp.AssemblyReader.read_list_initial_name_bound
#print axioms SectorLisp.AssemblyReader.read_object_initial_name_bound
