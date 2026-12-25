import SectorLispWasm.RepairedParsedRead
import SectorLisp.EvalHeap

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Pure original READ preserves allocation history, returns a live pointer,
and extends the initial heap. No machine outcome or tree representation is assumed. -/
def Duty (st out : AssemblyReader.ReaderState) (value : Ptr) : Prop :=
  HeapInvariant st.eval.data.heap st.eval.data.next →
    HeapInvariant out.eval.data.heap out.eval.data.next ∧
    OldPtr out.eval.data.next value ∧ Extends st.eval.data.heap out.eval.data.heap ∧
    st.eval.data.next≤out.eval.data.next

private theorem scan_child (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult) (out : AssemblyReader.ReaderState)
    (value : Ptr) (child : Duty (AssemblyReader.scanState context st result) out value) :
    Duty st out value := child

private theorem atom (st : AssemblyReader.ReaderState) (token : List X86.Byte) :
    Duty st (AssemblyReader.internState st token)
      (.atom (X86.internName token st.records st.finish).symbol) := by
  intro valid
  exact ⟨valid,True.intro,extends_refl _,Nat.le_refl _⟩

private theorem nil (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult) :
    Duty st (AssemblyReader.scanState context st result) (.atom 0) := by
  intro valid
  exact ⟨valid,True.intro,extends_refl _,Nat.le_refl _⟩

private theorem cons (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (headState tailState : AssemblyReader.ReaderState) (head tail : Ptr)
    (headDuty : Duty (AssemblyReader.scanState context st result) headState head)
    (tailDuty : Duty headState tailState tail) :
    Duty st (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next) := by
  intro valid
  obtain ⟨headValid,headLive,headExtension,headOrder⟩:=headDuty valid
  obtain ⟨tailValid,tailLive,tailExtension,tailOrder⟩:=tailDuty headValid
  have headBefore:=oldPtr_mono tailOrder headLive
  have allocated:=heapInvariant_write tailValid headBefore tailLive
  have extension:=write_extends (tailValid.fresh _ (Nat.le_refl _)) (head,tail)
  refine ⟨allocated,?_,extends_trans (extends_trans headExtension tailExtension) extension,?_⟩
  · change tailState.eval.data.next<tailState.eval.data.next+1; omega
  · change st.eval.data.next≤tailState.eval.data.next+1
    change st.eval.data.next≤headState.eval.data.next at headOrder
    omega

/-- All finite original Read derivations preserve the full heap invariant. -/
theorem read_invariant (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) : Duty st out value := by
  refine AssemblyReader.Read.rec
    (motive_1:=fun st out value _ _=>Duty st out value)
    (motive_2:=fun _ st out value _ _=>Duty st out value)
    (motive_3:=fun st out value _ _=>Duty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    exact scan_child context st result out value ih
  · intro st token opening nonempty; exact atom st token
  · intro st out value events child ih; exact ih
  · intro st result parsed closing; exact nil context st result
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    exact cons context st result headState tailState head tail ihHead ihTail

/-- All finite original ReadObject derivations preserve the full heap invariant. -/
theorem object_invariant (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadObject context token st out value events) : Duty st out value := by
  refine AssemblyReader.ReadObject.rec
    (motive_1:=fun st out value _ _=>Duty st out value)
    (motive_2:=fun _ st out value _ _=>Duty st out value)
    (motive_3:=fun st out value _ _=>Duty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    exact scan_child context st result out value ih
  · intro st token opening nonempty; exact atom st token
  · intro st out value events child ih; exact ih
  · intro st result parsed closing; exact nil context st result
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    exact cons context st result headState tailState head tail ihHead ihTail

/-- All finite original ReadList derivations preserve the full heap invariant. -/
theorem list_invariant (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadList context st out value events) : Duty st out value := by
  refine AssemblyReader.ReadList.rec
    (motive_1:=fun st out value _ _=>Duty st out value)
    (motive_2:=fun _ st out value _ _=>Duty st out value)
    (motive_3:=fun st out value _ _=>Duty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    exact scan_child context st result out value ih
  · intro st token opening nonempty; exact atom st token
  · intro st out value events child ih; exact ih
  · intro st result parsed closing; exact nil context st result
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    exact cons context st result headState tailState head tail ihHead ihTail

/-- Finite tree representation is derived from successful READ and allocation
history, rather than supplied as a post-READ semantic premise. -/
theorem read_represents (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events)
    (valid : HeapInvariant st.eval.data.heap st.eval.data.next) :
    HeapInvariant out.eval.data.heap out.eval.data.next ∧ OldPtr out.eval.data.next value ∧
    Extends st.eval.data.heap out.eval.data.heap ∧ st.eval.data.next≤out.eval.data.next ∧
    ∃ v,Represents out.eval.data.heap value v := by
  obtain ⟨after,live,extension,order⟩:=read_invariant context source valid
  exact ⟨after,live,extension,order,heapInvariant_represents after live⟩

/-- Every successful original outer READ starts with the actual empty source
heap and yields an ordered, filled, fresh heap and a finite represented root. -/
theorem initialized_read (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root events) :
    HeapInvariant parsed.eval.data.heap parsed.eval.data.next ∧ OldPtr parsed.eval.data.next root ∧
    ∃ v,Represents parsed.eval.data.heap root v := by
  have initial : HeapInvariant (InitialSource.reader world).eval.data.heap
      (InitialSource.reader world).eval.data.next := empty_heapInvariant
  obtain ⟨after,live,_,_,represented⟩:=read_represents browserReaderContext source initial
  exact ⟨after,live,represented⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_invariant

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.object_invariant

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.list_invariant

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_represents

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_read
