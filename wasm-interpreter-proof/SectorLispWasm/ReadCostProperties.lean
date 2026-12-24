import SectorLispWasm.ReadSourceEffects

namespace SectorLisp.WasmBridge
open Wasm

/-- Erasing the source cost certificate recovers the original Read specification. -/
theorem read_cost_erases (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : ReadCost context st out value events cost) : AssemblyReader.Read context st out value events := by
  refine ReadCost.rec
    (motive_1:=fun st out value events cost _=>AssemblyReader.Read context st out value events)
    (motive_2:=fun token st out value events cost _=>AssemblyReader.ReadObject context token st out value events)
    (motive_3:=fun st out value events cost _=>AssemblyReader.ReadList context st out value events)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro st result out value events cost parsed child ih; exact .token parsed ih
  · intro st token different nonempty; exact .atom different nonempty
  · intro st out value events cost child ih; exact .list ih
  · intro st result parsed closing; exact .nil parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact .cons parsed closing ihHead ihTail

/-- Erasing the source cost certificate recovers the original ReadObject specification. -/
theorem read_object_cost_erases (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : ReadObjectCost context token st out value events cost) : AssemblyReader.ReadObject context token st out value events := by
  refine ReadObjectCost.rec
    (motive_1:=fun st out value events cost _=>AssemblyReader.Read context st out value events)
    (motive_2:=fun token st out value events cost _=>AssemblyReader.ReadObject context token st out value events)
    (motive_3:=fun st out value events cost _=>AssemblyReader.ReadList context st out value events)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro st result out value events cost parsed child ih; exact .token parsed ih
  · intro st token different nonempty; exact .atom different nonempty
  · intro st out value events cost child ih; exact .list ih
  · intro st result parsed closing; exact .nil parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact .cons parsed closing ihHead ihTail

/-- Erasing the source cost certificate recovers the original ReadList specification. -/
theorem read_list_cost_erases (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : ReadListCost context st out value events cost) : AssemblyReader.ReadList context st out value events := by
  refine ReadListCost.rec
    (motive_1:=fun st out value events cost _=>AssemblyReader.Read context st out value events)
    (motive_2:=fun token st out value events cost _=>AssemblyReader.ReadObject context token st out value events)
    (motive_3:=fun st out value events cost _=>AssemblyReader.ReadList context st out value events)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro st result out value events cost parsed child ih; exact .token parsed ih
  · intro st token different nonempty; exact .atom different nonempty
  · intro st out value events cost child ih; exact .list ih
  · intro st result parsed closing; exact .nil parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact .cons parsed closing ihHead ihTail

/-- The finite cost bounds consumption and preserves exact source I/O and monotone state growth. -/
theorem read_cost_observations (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : ReadCost context st out value events cost) :
    ∃ consumed, ReadSourceEffects context st out events consumed ∧ consumed≤cost ∧ 0<cost := by
  refine ReadCost.rec
    (motive_1:=fun st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    (motive_2:=fun token st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    (motive_3:=fun st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro st result out value events cost parsed child ih
    obtain ⟨n,effects,bound,positive⟩:=ih
    exact ⟨result.consumed+n,(ReadSourceEffects.scan context st result parsed).trans effects,by omega,by omega⟩
  · intro st token different nonempty
    exact ⟨0,ReadSourceEffects.intern context st token,by omega,by omega⟩
  · intro st out value events cost child ih
    obtain ⟨n,effects,bound,positive⟩:=ih; exact ⟨n,effects,by omega,by omega⟩
  · intro st result parsed closing
    exact ⟨result.consumed,ReadSourceEffects.scan context st result parsed,by omega,by omega⟩
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    obtain ⟨nh,headEffects,headBound,headPositive⟩:=ihHead
    obtain ⟨nt,tailEffects,tailBound,tailPositive⟩:=ihTail
    have complete:=(((ReadSourceEffects.scan context st result parsed).trans headEffects).trans tailEffects).trans
      (ReadSourceEffects.alloc context tailState head tail)
    refine ⟨result.consumed+nh+nt,?_,by omega,by omega⟩
    simpa only [List.append_nil,Nat.add_zero] using complete

/-- The finite cost bounds consumption and preserves exact source I/O and monotone state growth. -/
theorem read_object_cost_observations (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : ReadObjectCost context token st out value events cost) :
    ∃ consumed, ReadSourceEffects context st out events consumed ∧ consumed≤cost ∧ 0<cost := by
  refine ReadObjectCost.rec
    (motive_1:=fun st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    (motive_2:=fun token st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    (motive_3:=fun st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro st result out value events cost parsed child ih
    obtain ⟨n,effects,bound,positive⟩:=ih
    exact ⟨result.consumed+n,(ReadSourceEffects.scan context st result parsed).trans effects,by omega,by omega⟩
  · intro st token different nonempty
    exact ⟨0,ReadSourceEffects.intern context st token,by omega,by omega⟩
  · intro st out value events cost child ih
    obtain ⟨n,effects,bound,positive⟩:=ih; exact ⟨n,effects,by omega,by omega⟩
  · intro st result parsed closing
    exact ⟨result.consumed,ReadSourceEffects.scan context st result parsed,by omega,by omega⟩
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    obtain ⟨nh,headEffects,headBound,headPositive⟩:=ihHead
    obtain ⟨nt,tailEffects,tailBound,tailPositive⟩:=ihTail
    have complete:=(((ReadSourceEffects.scan context st result parsed).trans headEffects).trans tailEffects).trans
      (ReadSourceEffects.alloc context tailState head tail)
    refine ⟨result.consumed+nh+nt,?_,by omega,by omega⟩
    simpa only [List.append_nil,Nat.add_zero] using complete

/-- The finite cost bounds consumption and preserves exact source I/O and monotone state growth. -/
theorem read_list_cost_observations (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (budget : ReadListCost context st out value events cost) :
    ∃ consumed, ReadSourceEffects context st out events consumed ∧ consumed≤cost ∧ 0<cost := by
  refine ReadListCost.rec
    (motive_1:=fun st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    (motive_2:=fun token st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    (motive_3:=fun st out value events cost _=>∃n,ReadSourceEffects context st out events n ∧ n≤cost ∧ 0<cost)
    ?_ ?_ ?_ ?_ ?_ budget
  · intro st result out value events cost parsed child ih
    obtain ⟨n,effects,bound,positive⟩:=ih
    exact ⟨result.consumed+n,(ReadSourceEffects.scan context st result parsed).trans effects,by omega,by omega⟩
  · intro st token different nonempty
    exact ⟨0,ReadSourceEffects.intern context st token,by omega,by omega⟩
  · intro st out value events cost child ih
    obtain ⟨n,effects,bound,positive⟩:=ih; exact ⟨n,effects,by omega,by omega⟩
  · intro st result parsed closing
    exact ⟨result.consumed,ReadSourceEffects.scan context st result parsed,by omega,by omega⟩
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    obtain ⟨nh,headEffects,headBound,headPositive⟩:=ihHead
    obtain ⟨nt,tailEffects,tailBound,tailPositive⟩:=ihTail
    have complete:=(((ReadSourceEffects.scan context st result parsed).trans headEffects).trans tailEffects).trans
      (ReadSourceEffects.alloc context tailState head tail)
    refine ⟨result.consumed+nh+nt,?_,by omega,by omega⟩
    simpa only [List.append_nil,Nat.add_zero] using complete

/-- Every finite original Read derivation has bounded ordered observations and source growth. -/
theorem read_source_observations (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) :
    ∃ cost consumed, ReadCost context st out value events cost ∧
      ReadSourceEffects context st out events consumed ∧ consumed≤cost ∧ 0<cost := by
  obtain ⟨cost,budget⟩:=read_cost_exists context source
  obtain ⟨n,effects,bound,positive⟩:=read_cost_observations context budget
  exact ⟨cost,n,budget,effects,bound,positive⟩

/-- Every finite original ReadObject derivation has bounded ordered observations and source growth. -/
theorem read_object_source_observations (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadObject context token st out value events) :
    ∃ cost consumed, ReadObjectCost context token st out value events cost ∧
      ReadSourceEffects context st out events consumed ∧ consumed≤cost ∧ 0<cost := by
  obtain ⟨cost,budget⟩:=read_object_cost_exists context source
  obtain ⟨n,effects,bound,positive⟩:=read_object_cost_observations context budget
  exact ⟨cost,n,budget,effects,bound,positive⟩

/-- Every finite original ReadList derivation has bounded ordered observations and source growth. -/
theorem read_list_source_observations (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadList context st out value events) :
    ∃ cost consumed, ReadListCost context st out value events cost ∧
      ReadSourceEffects context st out events consumed ∧ consumed≤cost ∧ 0<cost := by
  obtain ⟨cost,budget⟩:=read_list_cost_exists context source
  obtain ⟨n,effects,bound,positive⟩:=read_list_cost_observations context budget
  exact ⟨cost,n,budget,effects,bound,positive⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.read_cost_erases
#print axioms SectorLisp.WasmBridge.read_object_cost_erases
#print axioms SectorLisp.WasmBridge.read_list_cost_erases
#print axioms SectorLisp.WasmBridge.read_cost_observations
#print axioms SectorLisp.WasmBridge.read_object_cost_observations
#print axioms SectorLisp.WasmBridge.read_list_cost_observations
#print axioms SectorLisp.WasmBridge.read_source_observations
#print axioms SectorLisp.WasmBridge.read_object_source_observations
#print axioms SectorLisp.WasmBridge.read_list_source_observations
