import SectorLispWasm.NameEmpty

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- The actual bytes of a finite symbol name, with its terminating NUL. -/
structure NameStored (m : Memory) (offset : Nat) (name : List X86.Byte) : Prop where
  bytes : ∀ i byte, name[i]? = some byte → memoryView m.data (offset+i) = byte
  nul : memoryView m.data (offset+name.length) = 0

theorem NameStored.head {m : Memory} {offset : Nat} {byte : X86.Byte} {name : List X86.Byte}
    (stored : NameStored m offset (byte::name)) : memoryView m.data offset = byte := by
  simpa only [Nat.add_zero] using stored.bytes 0 byte (by simp)

theorem NameStored.tail {m : Memory} {offset : Nat} {byte : X86.Byte} {name : List X86.Byte}
    (stored : NameStored m offset (byte::name)) : NameStored m (offset+1) name := by
  refine ⟨?_,?_⟩
  · intro i b found
    have h := stored.bytes (i+1) b (by simpa using found)
    simpa only [Nat.add_assoc,Nat.add_comm 1 i] using h
  · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 name.length] using stored.nul

def nameWorld : HostWorld → List X86.Byte → HostWorld
  | w,[] => w
  | w,byte::name => nameWorld (characterWorld w (extendedByte byte)) name

theorem name_world_observations (w : HostWorld) (name : List X86.Byte) :
    (nameWorld w name).output = w.output ++
      (AssemblyPrinter.nameRequests browserPrintContext name).map (fun r => extendedByte r.character) ∧
    (nameWorld w name).events = w.events ++
      (AssemblyPrinter.nameRequests browserPrintContext name).map projectedRequest ∧
    (nameWorld w name).keys = w.keys ∧ (nameWorld w name).position = w.position ∧
    (nameWorld w name).mutations = w.mutations := by
  induction name generalizing w with
  | nil => simp [nameWorld,AssemblyPrinter.nameRequests]
  | cons byte name ih =>
    obtain ⟨out,events,keys,pos,mutation⟩ := ih (characterWorld w (extendedByte byte))
    refine ⟨?_,?_,keys,pos,mutation⟩
    · simpa only [nameWorld,AssemblyPrinter.nameRequests,List.flatMap_cons,List.map_append,
        List.append_assoc,characterWorld,hitWorld,character_request_bytes] using out
    · simpa only [nameWorld,AssemblyPrinter.nameRequests,List.flatMap_cons,List.map_append,
        List.append_assoc,characterWorld,hitWorld,character_request_events] using events

/-- The actual pending host context retains a prefix of constant argument values. -/
theorem llfill_values (lh : Llholed) (es : List AdministrativeInstruction) (values : List Wasm.Value) :
    llfill (llhPushConst lh values) es = vToEList values ++ llfill lh es := by
  cases lh <;> simp [llhPushConst,llfill,vToEList,List.map_append,List.append_assoc]

def valuesBrowserConfig (c : BrowserConfig) (values : List Wasm.Value) : BrowserConfig :=
  {c with code := vToEList values ++ c.code}

theorem browser_step_values {b : HostBindings} {a : BrowserAction} {c d : BrowserConfig}
    (step : BrowserStep b a c d) (values : List Wasm.Value) :
    BrowserStep b a (valuesBrowserConfig c values) (valuesBrowserConfig d values) := by
  cases step with
  | internal h =>
    simpa only [valuesBrowserConfig,List.append_nil] using
      BrowserStep.internal (reduce_context h (vToEList values) [] (v_to_e_is_const_list values))
  | @host s f es w tf index args lh reply pending response =>
    have source : es = llfill lh [.callHost tf (.hostfuncidx index) args] := (of_to_val _ _ pending).symm
    simp only [valuesBrowserConfig,source]
    simpa only [llfill_values] using
      browser_host_resume b s f w tf index args (llhPushConst lh values) reply response

theorem browser_run_values {b : HostBindings} {acts : List BrowserAction} {c d : BrowserConfig}
    (run : BrowserRun b acts c d) (values : List Wasm.Value) :
    BrowserRun b acts (valuesBrowserConfig c values) (valuesBrowserConfig d values) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih (browser_step_values step values)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.NameStored.head
#print axioms SectorLisp.WasmBridge.NameStored.tail
#print axioms SectorLisp.WasmBridge.name_world_observations
#print axioms SectorLisp.WasmBridge.llfill_values
#print axioms SectorLisp.WasmBridge.browser_step_values
#print axioms SectorLisp.WasmBridge.browser_run_values
