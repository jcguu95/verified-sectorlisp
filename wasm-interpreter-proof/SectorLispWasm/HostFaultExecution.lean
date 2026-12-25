import SectorLispWasm.HostFaultModel
import SectorLispWasm.HostFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Failed external import observations occur only at real typed pending host
calls. A failure does not supply a normal value or resume the native context. -/
def BrowserFaultAt (b : HostBindings) (c : BrowserConfig) (observation : HostFaultObservation) : Prop :=
  ∃ tf index args hole,
    toVal c.code=some (.callHostV tf (.hostfuncidx index) args hole) ∧
    browserHostType index=some tf ∧
    browserOutcome b index args c.store c.world=some (.failed observation)

/-- An actual Core/normal-host prefix followed by the host exception observation.
The prefix reuses BrowserRun unchanged; exceptions are not forged host replies. -/
def BrowserFailedExecution (b : HostBindings) (initial : BrowserConfig)
    (observation : HostFaultObservation) : Prop :=
  ∃ actions pending, BrowserRun b actions initial pending ∧ BrowserFaultAt b pending observation

/-- A recorded host exception excludes every normal reply from that boundary. -/
theorem browser_fault_no_normal_reply (b : HostBindings) (index : Nat)
    (args : List Wasm.Value) (s : StoreRecord) (w : HostWorld) (observation : HostFaultObservation)
    (fault : browserOutcome b index args s w=some (.failed observation)) :
    browserReply b index args s w=none := by
  rw [←browser_outcome_normal_projection,fault];rfl

/-- The normal machine remains terminal at the pending exception boundary;
external failure observations do not grant it any resumption or continuation. -/
theorem browser_fault_pending_terminal (b : HostBindings) (pending : BrowserConfig)
    (observation : HostFaultObservation) (fault : BrowserFaultAt b pending observation) :
    ∀ later final, BrowserRun b later pending final → later=[] ∧ final=pending := by
  obtain ⟨tf,index,args,hole,value,typed,outcome⟩ := fault
  have missing := browser_fault_no_normal_reply b index args pending.store pending.world observation outcome
  intro later final run
  exact browser_run_terminal run (browser_failure_step_impossible b pending.store pending.frame
    pending.world pending.code tf index args hole value missing)

private theorem failed_host_call (b : HostBindings) (s : StoreRecord) (f : Frame)
    (index address : Nat) (params results : List ValueType) (args : List Wasm.Value)
    (binding : f.inst.funcs[index]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf params results) (.hostfuncidx index)))
    (arguments : args.length=params.length) (typed : browserHostType index=some (.tf params results))
    (w : HostWorld) (observation : HostFaultObservation)
    (fault : browserOutcome b index args s w=some (.failed observation)) :
    BrowserFailedExecution b ⟨s,f,vToEList args++[.basic (.call index)],w⟩ observation := by
  have core := call_host_boundary s f index address index params results args binding closure arguments
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans core b w
  refine ⟨actions,⟨s,f,[.callHost (.tf params results) (.hostfuncidx index) args],w⟩,run,?_⟩
  exact ⟨.tf params results,index,args,.base [] [],to_of_val (.callHostV (.tf params results)
    (.hostfuncidx index) args (.base [] [])),typed,fault⟩

/-- Complete native write import call at capacity retains the appended word in
its failure observation. The pending host call is reached by real Core steps. -/
theorem write_limit_failed_execution (b : HostBindings) (s : StoreRecord) (f : Frame)
    (address : Nat) (byte : I32) (w : HostWorld)
    (binding : f.inst.funcs[1]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 1)))
    (full : 262144≤w.output.length) :
    BrowserFailedExecution b ⟨s,f,[const32 byte,.basic (.call 1)],w⟩
      ⟨s,{w with output := w.output++[byte]},.outputLimit⟩ := by
  exact failed_host_call b s f 1 address [.i32] [] [.int32 byte] binding closure rfl rfl w _
    (browser_output_limit_observation b s w byte full)

def hostWrittenStore (b : HostBindings) (s : StoreRecord) (m : Memory) (cell : Nat) (value : I32) : StoreRecord :=
  updSMem s (updateListAt s.mems b.memoryAddress (wordMemory m (cellAddress cell) value))

private theorem admitted_write_mutation (b : HostBindings) (s : StoreRecord) (m : Memory)
    (count : Global) (n value : I32) (event cell : Nat)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (live : cell<n.toNat) (room : cellAddress cell+4≤lengthMem m) :
    hostMutationOutcome b s ⟨event,cell,false,value⟩=
      some (.normal (hostWrittenStore b s m cell value)) := by
  simp [hostMutationOutcome,countLookup,countValue,memoryLookup,
    show ¬cell≥n.toNat by omega,room,hostWrittenStore]

/-- Earlier successful mutation writes survive a later outside-heap exception;
the event has not yet been pushed and the failing write never happens. -/
theorem event_mutation_failure_execution (b : HostBindings) (s : StoreRecord) (f : Frame)
    (m : Memory) (count : Global) (n value badValue kind a x c : I32) (cell bad address : Nat) (w : HostWorld)
    (binding : f.inst.funcs[2]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)))
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (live : cell<n.toNat) (room : cellAddress cell+4≤lengthMem m) (outside : bad≥n.toNat)
    (mutations : w.mutations=[⟨w.events.length,cell,false,value⟩,⟨w.events.length,bad,false,badValue⟩]) :
    BrowserFailedExecution b
      ⟨s,f,vToEList [.int32 kind,.int32 a,.int32 x,.int32 c]++[.basic (.call 2)],w⟩
      ⟨hostWrittenStore b s m cell value,w,.mutation .outsideHeap⟩ := by
  have first := admitted_write_mutation b s m count n value w.events.length cell
    countLookup countValue memoryLookup live room
  have second : hostMutationOutcome b (hostWrittenStore b s m cell value)
      ⟨w.events.length,bad,false,badValue⟩=some (.failed (hostWrittenStore b s m cell value) .outsideHeap) := by
    have countAfter : (hostWrittenStore b s m cell value).globals[b.countAddress]?=some count := countLookup
    simp [hostMutationOutcome,countAfter,countValue,outside]
  have failed : hostMutationsOutcome b w.events.length w.mutations s=
      some (.failed (hostWrittenStore b s m cell value) .outsideHeap) := by
    simp [mutations,hostMutationsOutcome,first,second]
  exact failed_host_call b s f 2 address [.i32,.i32,.i32,.i32] []
    [.int32 kind,.int32 a,.int32 x,.int32 c] binding closure rfl rfl w _
    (browser_mutation_fault_observation b s _ w kind a x c .outsideHeap failed)

/-- An event-limit exception retains both an admitted prior memory write and
the appended event, constructed from the actual initial store and mutation. -/
theorem event_limit_after_write_execution (b : HostBindings) (s : StoreRecord) (f : Frame)
    (m : Memory) (count : Global) (n value kind a x c : I32) (cell address : Nat) (w : HostWorld)
    (binding : f.inst.funcs[2]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)))
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (live : cell<n.toNat) (room : cellAddress cell+4≤lengthMem m)
    (full : 524288≤w.events.length) (mutations : w.mutations=[⟨w.events.length,cell,false,value⟩]) :
    BrowserFailedExecution b
      ⟨s,f,vToEList [.int32 kind,.int32 a,.int32 x,.int32 c]++[.basic (.call 2)],w⟩
      ⟨hostWrittenStore b s m cell value,{w with events := w.events++[browserEvent kind a x c]},.eventLimit⟩ := by
  have first := admitted_write_mutation b s m count n value w.events.length cell
    countLookup countValue memoryLookup live room
  have done : hostMutationsOutcome b w.events.length w.mutations s=
      some (.normal (hostWrittenStore b s m cell value)) := by
    simp [mutations,hostMutationsOutcome,first]
  exact failed_host_call b s f 2 address [.i32,.i32,.i32,.i32] []
    [.int32 kind,.int32 a,.int32 x,.int32 c] binding closure rfl rfl w _
    (browser_event_limit_observation b s _ w kind a x c full done)

/-- Earlier successful mutation writes survive a later memory-bounds exception;
the event has not yet been pushed and the failing write never happens. -/
theorem event_memory_failure_execution (b : HostBindings) (s : StoreRecord) (f : Frame)
    (m : Memory) (count : Global) (n value badValue kind a x c : I32) (cell bad address : Nat) (w : HostWorld)
    (binding : f.inst.funcs[2]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)))
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (live : cell<n.toNat) (room : cellAddress cell+4≤lengthMem m) (badLive : bad<n.toNat) (outside : lengthMem m<cellAddress bad+4)
    (mutations : w.mutations=[⟨w.events.length,cell,false,value⟩,⟨w.events.length,bad,false,badValue⟩]) :
    BrowserFailedExecution b
      ⟨s,f,vToEList [.int32 kind,.int32 a,.int32 x,.int32 c]++[.basic (.call 2)],w⟩
      ⟨hostWrittenStore b s m cell value,w,.mutation .outsideMemory⟩ := by
  have first := admitted_write_mutation b s m count n value w.events.length cell
    countLookup countValue memoryLookup live room
  have second : hostMutationOutcome b (hostWrittenStore b s m cell value)
      ⟨w.events.length,bad,false,badValue⟩=some (.failed (hostWrittenStore b s m cell value) .outsideMemory) := by
    have writtenLookup : (hostWrittenStore b s m cell value).mems[b.memoryAddress]?=
        some (wordMemory m (cellAddress cell) value) := by
      have bound : b.memoryAddress<s.mems.length := by
        by_cases h : b.memoryAddress<s.mems.length
        · exact h
        have absent := List.getElem?_eq_none (l := s.mems) (i := b.memoryAddress) (by omega)
        rw [memoryLookup] at absent
        contradiction
      change (updateListAt s.mems b.memoryAddress (wordMemory m (cellAddress cell) value))[b.memoryAddress]?=_
      rw [updateListAt_eq_set _ _ _ bound]
      exact List.getElem?_set_self bound
    have bounds : ¬cellAddress bad+4≤lengthMem (wordMemory m (cellAddress cell) value) := by
      rw [wordMemory_length m (cellAddress cell) value room];omega
    have countAfter : (hostWrittenStore b s m cell value).globals[b.countAddress]?=some count := countLookup
    simp [hostMutationOutcome,countAfter,countValue,
      show ¬bad≥n.toNat by omega,writtenLookup,bounds]

  have failed : hostMutationsOutcome b w.events.length w.mutations s=
      some (.failed (hostWrittenStore b s m cell value) .outsideMemory) := by
    simp [mutations,hostMutationsOutcome,first,second]
  exact failed_host_call b s f 2 address [.i32,.i32,.i32,.i32] []
    [.int32 kind,.int32 a,.int32 x,.int32 c] binding closure rfl rfl w _
    (browser_mutation_fault_observation b s _ w kind a x c .outsideMemory failed)


end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_fault_no_normal_reply
#print axioms SectorLisp.WasmBridge.browser_fault_pending_terminal
#print axioms SectorLisp.WasmBridge.write_limit_failed_execution
#print axioms SectorLisp.WasmBridge.event_mutation_failure_execution
#print axioms SectorLisp.WasmBridge.event_limit_after_write_execution

#print axioms SectorLisp.WasmBridge.event_memory_failure_execution
