import SectorLispWasm.PrintFailureBridge

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- The complete put32→emit24→emit23→event2 path retains the selected hit,
written byte and earlier admitted mutation write when a later cell is outside
the heap. The failing event has not been appended. No child execution, failure
state or packed return value is supplied as a premise. -/
theorem put_mutation_heap_failure (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (count : Global) (n value badValue registers byte : I32)
    (cell bad : Nat) (w : HostWorld)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (live : cell<n.toNat) (room : cellAddress cell+4≤lengthMem m) (outside : bad≥n.toNat)
    (outputRoom : w.output.length<262144)
    (mutations : w.mutations=[⟨w.events.length,cell,false,value⟩,⟨w.events.length,bad,false,badValue⟩]) :
    BrowserFailedExecution b ⟨s,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨hostWrittenStore b s m cell value,
        {hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]},
        .mutation .outsideHeap⟩ := by
  apply put_from_character_failure env b s caller w registers byte _ instanceEq funcs
  intro charFrame charInstance
  apply emit_character_from_byte_failure env.toOutputRuntime b s charFrame w byte _ charInstance funcs
  intro byteFrame byteInstance
  apply emit_byte_from_event_failure env.toOutputRuntime b s byteFrame
    (hitWorld w (if byte=13 then 38 else 39)) byte _ byteInstance funcs outputRoom
  intro eventFrame eventInstance
  have failure := event_mutation_failure_execution b s eventFrame m count n value badValue 1 byte 0 2
    cell bad env.eventAddress {hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]}
    (by rw [eventInstance];exact env.eventBinding) (by rw [funcs];exact env.eventClosure)
    countLookup countValue memoryLookup live room outside mutations
  simpa [vToEList,const32,hitWorld] using failure

/-- The same full put32 path preserves its byte/hit and earlier memory write
when a later live cell lies outside linear memory. That failed write and the
new event do not execute; the caller/register suffix remains suspended. -/
theorem put_mutation_memory_failure (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (m : Memory) (count : Global) (n value badValue registers byte : I32)
    (cell bad : Nat) (w : HostWorld)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (live : cell<n.toNat) (room : cellAddress cell+4≤lengthMem m)
    (badLive : bad<n.toNat) (outside : lengthMem m<cellAddress bad+4)
    (outputRoom : w.output.length<262144)
    (mutations : w.mutations=[⟨w.events.length,cell,false,value⟩,⟨w.events.length,bad,false,badValue⟩]) :
    BrowserFailedExecution b ⟨s,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨hostWrittenStore b s m cell value,
        {hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]},
        .mutation .outsideMemory⟩ := by
  apply put_from_character_failure env b s caller w registers byte _ instanceEq funcs
  intro charFrame charInstance
  apply emit_character_from_byte_failure env.toOutputRuntime b s charFrame w byte _ charInstance funcs
  intro byteFrame byteInstance
  apply emit_byte_from_event_failure env.toOutputRuntime b s byteFrame
    (hitWorld w (if byte=13 then 38 else 39)) byte _ byteInstance funcs outputRoom
  intro eventFrame eventInstance
  have failure := event_memory_failure_execution b s eventFrame m count n value badValue 1 byte 0 2
    cell bad env.eventAddress {hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]}
    (by rw [eventInstance];exact env.eventBinding) (by rw [funcs];exact env.eventClosure)
    countLookup countValue memoryLookup live room badLive outside mutations
  simpa [vToEList,const32,hitWorld] using failure

/-- Complete put32 output-limit failure retains the appended byte and hit;
its packed-register arithmetic and native return never execute. -/
theorem put_output_limit_failure (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (registers byte : I32)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (full : 262144≤w.output.length) :
    BrowserFailedExecution b ⟨s,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨s,{hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]},.outputLimit⟩ := by
  apply put_from_character_failure env b s caller w registers byte _ instanceEq funcs
  intro frame frameInstance
  exact emit_character_output_failure env.toOutputRuntime b s frame w byte frameInstance funcs full

/-- Complete put32 event-limit failure retains the appended byte/event and hit.
Configured mutations are excluded here and handled by the preceding entries. -/
theorem put_event_limit_failure (env : PutRuntime) (b : HostBindings) (s : StoreRecord)
    (caller : Frame) (w : HostWorld) (registers byte : I32)
    (instanceEq : caller.inst=env.inst) (funcs : s.funcs=env.funcs)
    (outputRoom : w.output.length<262144) (full : 524288≤w.events.length) (noMutations : w.mutations=[]) :
    BrowserFailedExecution b ⟨s,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨s,emittedWorld (hitWorld w (if byte=13 then 38 else 39)) byte,.eventLimit⟩ := by
  apply put_from_character_failure env b s caller w registers byte _ instanceEq funcs
  intro frame frameInstance
  exact emit_character_event_limit_failure env.toOutputRuntime b s frame w byte frameInstance funcs
    outputRoom full noMutations

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.put_mutation_heap_failure
#print axioms SectorLisp.WasmBridge.put_mutation_memory_failure
#print axioms SectorLisp.WasmBridge.put_output_limit_failure
#print axioms SectorLisp.WasmBridge.put_event_limit_failure
