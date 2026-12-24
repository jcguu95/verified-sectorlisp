import SectorLispWasm.HostNative
import SectorLispWasm.AllocFull

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual imported hit call, with its proved unique-rule update and normal return. -/
theorem browser_hit_call (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (address : Nat) (rule : I32)
    (binding : f.inst.funcs[3]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts ⟨s,f,[const32 rule,.basic (.call 3)],w⟩
      ⟨s,f,[],{w with rules := if rule ∈ w.rules then w.rules else rule::w.rules}⟩ := by
  obtain ⟨acts,_,run⟩ := browser_call_execution b s f w 3 address 3 [.i32] [] [.int32 rule]
    _ binding closure rfl (browser_hit b s w rule)
  exact ⟨_,run⟩

/-- Actual imported read_key call consumes exactly the next available key. -/
theorem browser_read_call (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (address : Nat) (key : I32)
    (binding : f.inst.funcs[0]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [] [.i32]) (.hostfuncidx 0)))
    (found : w.keys[w.position]? = some key) :
    ∃ acts, BrowserRun b acts ⟨s,f,[.basic (.call 0)],w⟩
      ⟨s,f,[const32 key],{w with position := w.position+1}⟩ := by
  obtain ⟨acts,_,run⟩ := browser_call_execution b s f w 0 address 0 [] [.i32] []
    _ binding closure rfl (browser_read_next b s w key found)
  exact ⟨_,run⟩

/-- Actual imported write_byte call appends the specified byte under the browser output bound. -/
theorem browser_write_call (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (address : Nat) (byte : I32)
    (binding : f.inst.funcs[1]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 1)))
    (room : w.output.length < 262144) :
    ∃ acts, BrowserRun b acts ⟨s,f,[const32 byte,.basic (.call 1)],w⟩
      ⟨s,f,[],{w with output := w.output ++ [byte]}⟩ := by
  obtain ⟨acts,_,run⟩ := browser_call_execution b s f w 1 address 1 [.i32] [] [.int32 byte]
    _ binding closure rfl (browser_write b s w byte room)
  exact ⟨_,run⟩

/-- Actual imported event call includes all configured memory mutations before the ordered event. -/
theorem browser_event_call (b : HostBindings) (s s' : StoreRecord) (f : Frame) (w : HostWorld)
    (address : Nat) (kind a x c : I32)
    (binding : f.inst.funcs[2]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)))
    (mutations : applyHostMutations b w.events.length w.mutations s = some s')
    (room : w.events.length < 524288) :
    ∃ acts, BrowserRun b acts ⟨s,f,[const32 kind,const32 a,const32 x,const32 c,.basic (.call 2)],w⟩
      ⟨s',f,[],{w with events := w.events ++ [browserEvent kind a x c]}⟩ := by
  obtain ⟨acts,_,run⟩ := browser_call_execution b s f w 2 address 2 [.i32,.i32,.i32,.i32] []
    [.int32 kind,.int32 a,.int32 x,.int32 c] _ binding closure rfl
    (browser_event b s s' w kind a x c mutations room)
  exact ⟨_,run⟩

/-- The complete allocation proof embeds unchanged into the mixed machine/host execution model. -/
theorem browser_alloc_call (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (w : HostWorld) (m : Memory) (heap : Heap) (next address : Nat) (p q : Ptr)
    (h : AllocContext s inst m next)
    (binding : caller.inst.funcs[12]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body))
    (stored : HeapStored heap next (memoryView m.data)) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)],w⟩
      ⟨fullAllocStore s m next h p q,caller,[const32 (runtimeWord (.cell next))],w⟩ ∧
      (∀ a ∈ acts, a = .internal) ∧
      HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
        (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next p q).data) := by
  obtain ⟨exec,representation⟩ := alloc_call_execution s caller inst m heap next address p q h binding closure stored
  obtain ⟨acts,run,internal⟩ := browser_run_of_reduceTrans exec b w
  exact ⟨acts,run,internal,representation⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_hit_call
#print axioms SectorLisp.WasmBridge.browser_read_call
#print axioms SectorLisp.WasmBridge.browser_write_call
#print axioms SectorLisp.WasmBridge.browser_event_call
#print axioms SectorLisp.WasmBridge.browser_alloc_call
