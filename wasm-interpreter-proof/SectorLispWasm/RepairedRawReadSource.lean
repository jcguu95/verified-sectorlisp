import SectorLispWasm.RepairedRawFieldView

namespace SectorLisp.WasmBridge.RepairedReader

/-- The original parser's final heap, cache, names and I/O, with its native
    decoder-admitted field view at the evaluator boundary. -/
def refreshRawFields (st : AssemblyReader.ReaderState) : AssemblyReader.ReaderState :=
  {st with eval := {st.eval with atomicFields := rawFields (recordByte st.records)}}

/-- This boundary exposes the actual final name bytes. The parser is the
    existing original Read relation; no metadata witnesses are identified. -/
def ReadRawFields (context : AssemblyReader.ReaderContext)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) : Prop :=
  ∃ parsed, AssemblyReader.Read context st parsed value events ∧ out = refreshRawFields parsed

theorem refresh_raw_fields_frame (st : AssemblyReader.ReaderState) :
    (refreshRawFields st).eval.data = st.eval.data ∧
    (refreshRawFields st).eval.cache = st.eval.cache ∧
    (refreshRawFields st).eval.world = st.eval.world ∧
    (refreshRawFields st).records = st.records ∧
    (refreshRawFields st).finish = st.finish ∧
    (refreshRawFields st).pending = st.pending := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem read_raw_fields_of_read {context : AssemblyReader.ReaderContext}
    {st parsed : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st parsed value events) :
    ReadRawFields context st (refreshRawFields parsed) value events := ⟨parsed,source,rfl⟩

theorem read_raw_fields_source {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : ReadRawFields context st out value events) :
    ∃ parsed, AssemblyReader.Read context st parsed value events ∧
      out.eval.data = parsed.eval.data ∧ out.eval.cache = parsed.eval.cache ∧
      out.eval.world = parsed.eval.world ∧ out.records = parsed.records ∧
      out.finish = parsed.finish ∧ out.pending = parsed.pending ∧
      out.eval.atomicFields = rawFields (recordByte parsed.records) := by
  obtain ⟨parsed,read,rfl⟩ := source
  exact ⟨parsed,read,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.refresh_raw_fields_frame
#print axioms SectorLisp.WasmBridge.RepairedReader.read_raw_fields_of_read
#print axioms SectorLisp.WasmBridge.RepairedReader.read_raw_fields_source
