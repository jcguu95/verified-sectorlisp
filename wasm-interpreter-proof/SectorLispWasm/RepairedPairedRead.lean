import SectorLispWasm.RepairedHeapPairing
import SectorLispWasm.RepairedRawReadValue

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The original reader keeps its partial atomic fields. Parsing observes the
shared keyboard world/cache and symbol records while allocating paired cells;
full field-map equality is unnecessary. -/
structure PairedReaderState (source actual : AssemblyReader.ReaderState) (sigma : Nat → Nat) : Prop where
  heap : HeapPairing source.eval.data actual.eval.data sigma
  cache : source.eval.cache=actual.eval.cache
  world : source.eval.world=actual.eval.world
  records : source.records=actual.records
  finish : source.finish=actual.finish
  pending : source.pending=actual.pending

/-- Scanning the same keys preserves complete paired heaps and exact names. -/
theorem PairedReaderState.scan {source actual : AssemblyReader.ReaderState} {sigma : Nat → Nat}
    (paired : PairedReaderState source actual sigma) (context : AssemblyReader.ReaderContext)
    (result : X86.TokenScanResult) :
    PairedReaderState (AssemblyReader.scanState context source result) (AssemblyReader.scanState context actual result) sigma := by
  refine ⟨paired.heap,rfl,?_,paired.records,paired.finish,rfl⟩
  simp only [AssemblyReader.scanState,AssemblyReader.scanRequests,paired.world]

/-- Interning shares names and cache without changing original atomic fields. -/
theorem PairedReaderState.intern {source actual : AssemblyReader.ReaderState} {sigma : Nat → Nat}
    (paired : PairedReaderState source actual sigma) (token : List X86.Byte) :
    PairedReaderState (AssemblyReader.internState source token) (AssemblyReader.internState actual token) sigma := by
  refine ⟨paired.heap,rfl,paired.world,?_,?_,paired.pending⟩ <;>
    simp only [AssemblyReader.internState,paired.records,paired.finish]

/-- Every parser allocation retains exact mapped fields and future root. -/
theorem PairedReaderState.alloc {source actual : AssemblyReader.ReaderState} {sigma : Nat → Nat}
    (paired : PairedReaderState source actual sigma) (head tail : Ptr) :
    PairedReaderState (AssemblyReader.allocState source head tail)
      (AssemblyReader.allocState actual (mapPtr sigma head) (mapPtr sigma tail)) sigma ∧
    mapPtr sigma (.cell source.eval.data.next)=.cell actual.eval.data.next := by
  refine ⟨⟨heap_pairing_alloc paired.heap head tail,paired.cache,paired.world,
    paired.records,paired.finish,paired.pending⟩,?_⟩
  rw [mapPtr,paired.heap.future _ (Nat.le_refl _),paired.heap.nextEq]

/-- Native31 pending reset preserves the original/actual reader pairing. -/
theorem PairedReaderState.raw {source actual : AssemblyReader.ReaderState} {sigma : Nat → Nat}
    (paired : PairedReaderState source actual sigma) :
    PairedReaderState (RepairedReader.readRawState source) (RepairedReader.readRawState actual) sigma :=
  by
  refine ⟨paired.heap,paired.cache,paired.world,paired.records,paired.finish,?_⟩
  simp only [RepairedReader.readRawState,paired.cache]

/-- Every finite original ReadCost constructs a paired parser derivation
with identical cost and ordered BIOS events, mapped result and full final heap.
All five mutual constructors are proved; no child or target derivation is assumed. -/
theorem paired_read_cost (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost context st out value events cost)
    (actual : AssemblyReader.ReaderState) (sigma : Nat → Nat) (paired : PairedReaderState st actual sigma) :
    ∃ target,ReadCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma := by
  refine ReadCost.rec
    (motive_1:=fun st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    (motive_2:=fun token st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadObjectCost context token actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    (motive_3:=fun st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadListCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    ?_ ?_ ?_ ?_ ?_ source actual sigma paired
  · intro st result out value events cost parsed child ih actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    obtain ⟨target,childCost,final⟩:=ih _ sigma (paired.scan context result)
    refine ⟨target,?_,final⟩
    simpa only [AssemblyReader.scanEvents,paired.world] using ReadCost.token actualScan childCost
  · intro st token different nonempty actual sigma paired
    refine ⟨AssemblyReader.internState actual token,?_,paired.intern token⟩
    simpa only [mapPtr,paired.records,paired.finish] using
      (ReadObjectCost.atom (context:=context) (st:=actual) different nonempty)
  · intro st out value events cost child ih actual sigma paired
    obtain ⟨target,childCost,final⟩:=ih actual sigma paired
    exact ⟨target,.opening childCost,final⟩
  · intro st result parsed closing actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    refine ⟨AssemblyReader.scanState context actual result,?_,paired.scan context result⟩
    simpa only [mapPtr,AssemblyReader.scanEvents,paired.world] using ReadListCost.nil actualScan closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    obtain ⟨actualHead,headRead,headPair⟩:=ihHead _ sigma (paired.scan context result)
    obtain ⟨actualTail,tailRead,tailPair⟩:=ihTail actualHead sigma headPair
    obtain ⟨final,root⟩:=tailPair.alloc head tail
    refine ⟨AssemblyReader.allocState actualTail (mapPtr sigma head) (mapPtr sigma tail),?_,final⟩
    rw [root]
    simpa only [AssemblyReader.scanEvents,paired.world] using ReadListCost.cons actualScan closing headRead tailRead

/-- Every finite original ReadObjectCost constructs a paired parser derivation
with identical cost and ordered BIOS events, mapped result and full final heap.
All five mutual constructors are proved; no child or target derivation is assumed. -/
theorem paired_read_object_cost (context : AssemblyReader.ReaderContext) (token : List X86.Byte)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadObjectCost context token st out value events cost)
    (actual : AssemblyReader.ReaderState) (sigma : Nat → Nat) (paired : PairedReaderState st actual sigma) :
    ∃ target,ReadObjectCost context token actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma := by
  refine ReadObjectCost.rec
    (motive_1:=fun st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    (motive_2:=fun token st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadObjectCost context token actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    (motive_3:=fun st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadListCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    ?_ ?_ ?_ ?_ ?_ source actual sigma paired
  · intro st result out value events cost parsed child ih actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    obtain ⟨target,childCost,final⟩:=ih _ sigma (paired.scan context result)
    refine ⟨target,?_,final⟩
    simpa only [AssemblyReader.scanEvents,paired.world] using ReadCost.token actualScan childCost
  · intro st token different nonempty actual sigma paired
    refine ⟨AssemblyReader.internState actual token,?_,paired.intern token⟩
    simpa only [mapPtr,paired.records,paired.finish] using
      (ReadObjectCost.atom (context:=context) (st:=actual) different nonempty)
  · intro st out value events cost child ih actual sigma paired
    obtain ⟨target,childCost,final⟩:=ih actual sigma paired
    exact ⟨target,.opening childCost,final⟩
  · intro st result parsed closing actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    refine ⟨AssemblyReader.scanState context actual result,?_,paired.scan context result⟩
    simpa only [mapPtr,AssemblyReader.scanEvents,paired.world] using ReadListCost.nil actualScan closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    obtain ⟨actualHead,headRead,headPair⟩:=ihHead _ sigma (paired.scan context result)
    obtain ⟨actualTail,tailRead,tailPair⟩:=ihTail actualHead sigma headPair
    obtain ⟨final,root⟩:=tailPair.alloc head tail
    refine ⟨AssemblyReader.allocState actualTail (mapPtr sigma head) (mapPtr sigma tail),?_,final⟩
    rw [root]
    simpa only [AssemblyReader.scanEvents,paired.world] using ReadListCost.cons actualScan closing headRead tailRead

/-- Every finite original ReadListCost constructs a paired parser derivation
with identical cost and ordered BIOS events, mapped result and full final heap.
All five mutual constructors are proved; no child or target derivation is assumed. -/
theorem paired_read_list_cost (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadListCost context st out value events cost)
    (actual : AssemblyReader.ReaderState) (sigma : Nat → Nat) (paired : PairedReaderState st actual sigma) :
    ∃ target,ReadListCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma := by
  refine ReadListCost.rec
    (motive_1:=fun st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    (motive_2:=fun token st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadObjectCost context token actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    (motive_3:=fun st out value events cost _=>∀ actual sigma,PairedReaderState st actual sigma →
      ∃ target,ReadListCost context actual target (mapPtr sigma value) events cost ∧ PairedReaderState out target sigma)
    ?_ ?_ ?_ ?_ ?_ source actual sigma paired
  · intro st result out value events cost parsed child ih actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    obtain ⟨target,childCost,final⟩:=ih _ sigma (paired.scan context result)
    refine ⟨target,?_,final⟩
    simpa only [AssemblyReader.scanEvents,paired.world] using ReadCost.token actualScan childCost
  · intro st token different nonempty actual sigma paired
    refine ⟨AssemblyReader.internState actual token,?_,paired.intern token⟩
    simpa only [mapPtr,paired.records,paired.finish] using
      (ReadObjectCost.atom (context:=context) (st:=actual) different nonempty)
  · intro st out value events cost child ih actual sigma paired
    obtain ⟨target,childCost,final⟩:=ih actual sigma paired
    exact ⟨target,.opening childCost,final⟩
  · intro st result parsed closing actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    refine ⟨AssemblyReader.scanState context actual result,?_,paired.scan context result⟩
    simpa only [mapPtr,AssemblyReader.scanEvents,paired.world] using ReadListCost.nil actualScan closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail actual sigma paired
    have actualScan : X86.scanToken actual.pending [] actual.eval.world.keys=some result := by
      rw [←paired.pending,←paired.world];exact parsed
    obtain ⟨actualHead,headRead,headPair⟩:=ihHead _ sigma (paired.scan context result)
    obtain ⟨actualTail,tailRead,tailPair⟩:=ihTail actualHead sigma headPair
    obtain ⟨final,root⟩:=tailPair.alloc head tail
    refine ⟨AssemblyReader.allocState actualTail (mapPtr sigma head) (mapPtr sigma tail),?_,final⟩
    rw [root]
    simpa only [AssemblyReader.scanEvents,paired.world] using ReadListCost.cons actualScan closing headRead tailRead


end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.scan
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.intern
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.alloc
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.raw
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_read_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_read_object_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_read_list_cost
