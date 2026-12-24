import SectorLispWasm.WordMemory
import SectorLispWasm.Globals

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

inductive HostEvent where
  | keyboard (a b : I32)
  | teletype (a b c : I32)
  deriving DecidableEq, Repr

structure HostMutation where
  event : Nat
  cell : Nat
  cdr : Bool
  value : I32
  deriving DecidableEq, Repr

/-- The browser worker's observable state, including its optional test mutations. -/
structure HostWorld where
  keys : List I32 := []
  position : Nat := 0
  output : List I32 := []
  events : List HostEvent := []
  rules : List I32 := []
  mutations : List HostMutation := []
  deriving DecidableEq, Repr

/-- Exported memory/count addresses; module instantiation must supply their bindings. -/
structure HostBindings where
  memoryAddress : Nat
  countAddress : Nat
  deriving DecidableEq, Repr

structure HostReply where
  store : StoreRecord
  values : List Wasm.Value
  world : HostWorld

def applyHostMutation (b : HostBindings) (s : StoreRecord) (u : HostMutation) : Option StoreRecord := do
  let count ← s.globals[b.countAddress]?
  let .int32 n := count.val | none
  if u.cell ≥ n.toNat then none else do
    let m ← s.mems[b.memoryAddress]?
    let a := cellAddress u.cell + if u.cdr then 4 else 0
    if a+4 ≤ lengthMem m then
      some (updSMem s (updateListAt s.mems b.memoryAddress (wordMemory m a u.value)))
    else none

def applyHostMutations (b : HostBindings) (event : Nat) : List HostMutation → StoreRecord → Option StoreRecord
  | [], s => some s
  | u::us, s => do
      let s' ← if u.event = event then applyHostMutation b s u else some s
      applyHostMutations b event us s'

def browserEvent (kind a b c : I32) : HostEvent :=
  if kind = 0 then .keyboard a b else .teletype a b c

/-- Normal replies of the exact five imports. Limit errors and abort have no normal reply.
No arbitrary host return or arbitrary store update is allowed. -/
def browserReply (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) : Option HostReply :=
  match index,args with
  | 0,[] => match w.keys[w.position]? with
    | some key => some ⟨s,[.int32 key],{w with position := w.position+1}⟩
    | none => some ⟨s,[.int32 (-1)],w⟩
  | 1,[.int32 byte] =>
    if w.output.length < 262144 then some ⟨s,[],{w with output := w.output ++ [byte]}⟩ else none
  | 2,[.int32 kind,.int32 a,.int32 x,.int32 c] => do
    let s' ← applyHostMutations b w.events.length w.mutations s
    if w.events.length < 524288 then
      some ⟨s',[],{w with events := w.events ++ [browserEvent kind a x c]}⟩ else none
  | 3,[.int32 rule] => some ⟨s,[],{w with rules := if rule ∈ w.rules then w.rules else rule::w.rules}⟩
  | _,_ => none

def browserHostType : Nat → Option FunctionType
  | 0 => some (.tf [] [.i32])
  | 1 => some (.tf [.i32] [])
  | 2 => some (.tf [.i32,.i32,.i32,.i32] [])
  | 3 => some (.tf [.i32] [])
  | 4 => some (.tf [.i32,.i32] [])
  | _ => none

/-- A typed successful host boundary, constrained by the browser import contract. -/
def BrowserResponse (b : HostBindings) (tf : FunctionType) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) (reply : HostReply) : Prop :=
  browserHostType index = some tf ∧ browserReply b index args s w = some reply

theorem browser_read_next (b : HostBindings) (s : StoreRecord) (w : HostWorld) (key : I32)
    (found : w.keys[w.position]? = some key) :
    BrowserResponse b (.tf [] [.i32]) 0 [] s w ⟨s,[.int32 key],{w with position := w.position+1}⟩ := by
  simp [BrowserResponse,browserHostType,browserReply,found]

theorem browser_read_eof (b : HostBindings) (s : StoreRecord) (w : HostWorld)
    (ended : w.keys[w.position]? = none) :
    BrowserResponse b (.tf [] [.i32]) 0 [] s w ⟨s,[.int32 (-1)],w⟩ := by
  simp [BrowserResponse,browserHostType,browserReply,ended]

theorem browser_write (b : HostBindings) (s : StoreRecord) (w : HostWorld) (byte : I32)
    (room : w.output.length < 262144) :
    BrowserResponse b (.tf [.i32] []) 1 [.int32 byte] s w ⟨s,[],{w with output := w.output ++ [byte]}⟩ := by
  simp [BrowserResponse,browserHostType,browserReply,room]

theorem browser_hit (b : HostBindings) (s : StoreRecord) (w : HostWorld) (rule : I32) :
    BrowserResponse b (.tf [.i32] []) 3 [.int32 rule] s w
      ⟨s,[],{w with rules := if rule ∈ w.rules then w.rules else rule::w.rules}⟩ := by
  simp [BrowserResponse,browserHostType,browserReply]

theorem browser_event (b : HostBindings) (s s' : StoreRecord) (w : HostWorld) (kind a x c : I32)
    (mutations : applyHostMutations b w.events.length w.mutations s = some s')
    (room : w.events.length < 524288) :
    BrowserResponse b (.tf [.i32,.i32,.i32,.i32] []) 2 [.int32 kind,.int32 a,.int32 x,.int32 c] s w
      ⟨s',[],{w with events := w.events ++ [browserEvent kind a x c]}⟩ := by
  simp [BrowserResponse,browserHostType,browserReply,mutations,room]

theorem browser_event_no_mutations (b : HostBindings) (s : StoreRecord) (w : HostWorld) (kind a x c : I32)
    (noMutations : w.mutations = []) (room : w.events.length < 524288) :
    BrowserResponse b (.tf [.i32,.i32,.i32,.i32] []) 2 [.int32 kind,.int32 a,.int32 x,.int32 c] s w
      ⟨s,[],{w with events := w.events ++ [browserEvent kind a x c]}⟩ :=
  browser_event b s s w kind a x c (by rw [noMutations]; rfl) room

theorem browser_abort_no_reply (b : HostBindings) (s : StoreRecord) (w : HostWorld) (code detail : I32) :
    browserReply b 4 [.int32 code,.int32 detail] s w = none := rfl

theorem browser_hit_idempotent (b : HostBindings) (s : StoreRecord) (w : HostWorld) (rule : I32)
    (present : rule ∈ w.rules) : browserReply b 3 [.int32 rule] s w = some ⟨s,[],w⟩ := by
  simp [browserReply,present]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_read_next
#print axioms SectorLisp.WasmBridge.browser_read_eof
#print axioms SectorLisp.WasmBridge.browser_write
#print axioms SectorLisp.WasmBridge.browser_hit
#print axioms SectorLisp.WasmBridge.browser_event
#print axioms SectorLisp.WasmBridge.browser_event_no_mutations
#print axioms SectorLisp.WasmBridge.browser_abort_no_reply
#print axioms SectorLisp.WasmBridge.browser_hit_idempotent
