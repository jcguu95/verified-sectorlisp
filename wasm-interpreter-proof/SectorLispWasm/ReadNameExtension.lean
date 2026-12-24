import SectorLispWasm.SourceNames

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Original intern either retains the entire old table or appends one record.
No SOURCE uniqueness or future machine execution is required. -/
theorem intern_source_names_extension (st : AssemblyReader.ReaderState) (token : List X86.Byte) :
    SourceNamesExtension (.ofReader st) (.ofReader (AssemblyReader.internState st token)) := by
  rcases X86.intern_name_table_cases token st.records st.finish with old | fresh
  · exact ⟨[],by simpa [SourceNames.ofReader,AssemblyReader.internState] using old.1,
      by simpa [SourceNames.ofReader,AssemblyReader.internState,old.2]⟩
  · exact ⟨[(st.finish,token)],by simpa [SourceNames.ofReader,AssemblyReader.internState] using fresh.1,
      by simp only [SourceNames.ofReader,AssemblyReader.internState]; rw [fresh.2.1]; omega⟩

/-- ALL original finite ReadCost branches retain every existing record and only
advance the name frontier, independently of a machine state or run. -/
theorem read_cost_names_extension (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost context st out value events cost) : SourceNamesExtension (.ofReader st) (.ofReader out) := by
  refine ReadCost.rec
    (motive_1:=fun st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    (motive_2:=fun token st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    (motive_3:=fun st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    simpa only [SourceNames.ofReader,AssemblyReader.scanState] using ih
  · intro st token different nonempty
    exact intern_source_names_extension st token
  · intro st out value events cost child ih
    exact ih
  · intro st result parsed closing
    exact SourceNamesExtension.refl (.ofReader st)
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    simpa only [SourceNames.ofReader,AssemblyReader.scanState,AssemblyReader.allocState] using ihHead.trans ihTail

/-- ALL original finite ReadObjectCost branches retain every existing record and only
advance the name frontier, independently of a machine state or run. -/
theorem read_object_cost_names_extension (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadObjectCost context token st out value events cost) : SourceNamesExtension (.ofReader st) (.ofReader out) := by
  refine ReadObjectCost.rec
    (motive_1:=fun st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    (motive_2:=fun token st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    (motive_3:=fun st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    simpa only [SourceNames.ofReader,AssemblyReader.scanState] using ih
  · intro st token different nonempty
    exact intern_source_names_extension st token
  · intro st out value events cost child ih
    exact ih
  · intro st result parsed closing
    exact SourceNamesExtension.refl (.ofReader st)
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    simpa only [SourceNames.ofReader,AssemblyReader.scanState,AssemblyReader.allocState] using ihHead.trans ihTail

/-- ALL original finite ReadListCost branches retain every existing record and only
advance the name frontier, independently of a machine state or run. -/
theorem read_list_cost_names_extension (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadListCost context st out value events cost) : SourceNamesExtension (.ofReader st) (.ofReader out) := by
  refine ReadListCost.rec
    (motive_1:=fun st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    (motive_2:=fun token st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    (motive_3:=fun st out value events cost _=>SourceNamesExtension (.ofReader st) (.ofReader out))
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    simpa only [SourceNames.ofReader,AssemblyReader.scanState] using ih
  · intro st token different nonempty
    exact intern_source_names_extension st token
  · intro st out value events cost child ih
    exact ih
  · intro st result parsed closing
    exact SourceNamesExtension.refl (.ofReader st)
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    simpa only [SourceNames.ofReader,AssemblyReader.scanState,AssemblyReader.allocState] using ihHead.trans ihTail

/-- The ORIGINAL reader relation itself supplies the extension certificate. -/
theorem read_names_extension (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) : SourceNamesExtension (.ofReader st) (.ofReader out) := by
  obtain ⟨cost,budget⟩:=read_cost_exists context source
  exact read_cost_names_extension context budget

/-- The ORIGINAL reader relation itself supplies the extension certificate. -/
theorem read_object_names_extension (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadObject context token st out value events) : SourceNamesExtension (.ofReader st) (.ofReader out) := by
  obtain ⟨cost,budget⟩:=read_object_cost_exists context source
  exact read_object_cost_names_extension context budget

/-- The ORIGINAL reader relation itself supplies the extension certificate. -/
theorem read_list_names_extension (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadList context st out value events) : SourceNamesExtension (.ofReader st) (.ofReader out) := by
  obtain ⟨cost,budget⟩:=read_list_cost_exists context source
  exact read_list_cost_names_extension context budget

/-- Every spelling visible before an ORIGINAL finite READ remains visible after it.
The result follows through every scan, nested object/list, allocation and intern. -/
theorem read_preserves_spelling (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events)
    {offset : Nat} {name : List X86.Byte}
    (found : (SourceNames.ofReader st).spelling offset=some name) :
    (SourceNames.ofReader out).spelling offset=some name :=
  (read_names_extension context source).spelling found

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_source_names_extension
#print axioms SectorLisp.WasmBridge.read_cost_names_extension
#print axioms SectorLisp.WasmBridge.read_object_cost_names_extension
#print axioms SectorLisp.WasmBridge.read_list_cost_names_extension
#print axioms SectorLisp.WasmBridge.read_names_extension
#print axioms SectorLisp.WasmBridge.read_object_names_extension
#print axioms SectorLisp.WasmBridge.read_list_names_extension
#print axioms SectorLisp.WasmBridge.read_preserves_spelling
