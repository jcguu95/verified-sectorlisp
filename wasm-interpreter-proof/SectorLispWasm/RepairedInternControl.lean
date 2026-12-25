import SectorLispWasm.InternFallbackRepair
import SectorLispWasm.InternNames
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedIntern
open Wasm
def internBuiltinCode (f : Frame) (code : List AdministrativeInstruction) : List AdministrativeInstruction :=
  [.local 1 f [.label 1 [] ([.label 0 [] [internBuiltinLoopLabel code]] ++ toEList InternFallbackRepair.suffix)]]

/-- Lift all real internal and host transitions into the original builtin-loop/native context. -/
theorem intern_builtin_context {b : HostBindings} {acts : List BrowserAction}
    {s s' : StoreRecord} {f f' caller : Frame} {w w' : HostWorld} {es es' : List AdministrativeInstruction}
    (run : BrowserRun b acts ⟨s,f,es,w⟩ ⟨s',f',es',w'⟩) :
    BrowserRun b acts ⟨s,caller,internBuiltinCode f es,w⟩ ⟨s',caller,internBuiltinCode f' es',w'⟩ := by
  exact browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_label run 0 [internBuiltinLoopInstruction]) 0 [])
      (toEList InternFallbackRepair.suffix)) 1 []) caller 1

/-- A successful iteration reopens its real loop before the next source-induction step. -/
theorem intern_builtin_repeat {b : HostBindings} {acts : List BrowserAction}
    {s : StoreRecord} {f f' caller : Frame} {w : HostWorld}
    (run : BrowserRun b acts ⟨s,f,toEList InternBody.builtinBody,w⟩ ⟨s,f',[.basic (.br 0)],w⟩) :
    ∃ actions, BrowserRun b actions ⟨s,caller,internBuiltinCode f (toEList InternBody.builtinBody),w⟩
      ⟨s,caller,internBuiltinCode f' (toEList InternBody.builtinBody),w⟩ := by
  have branch : Reduce s f' [internBuiltinLoopLabel [.basic (.br 0)]] s f' [internBuiltinLoopInstruction] := by
    exact .simple (.br (vs := []) (n := 0) (es := [internBuiltinLoopInstruction]) 0 (.base [] []) rfl rfl
      (by simp [lfilled,lfill,constList]))
  have reopen : Reduce s f' [internBuiltinLoopInstruction] s f' [internBuiltinLoopLabel (toEList InternBody.builtinBody)] :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have step1 : ReduceTuple (s,caller,internBuiltinCode f' [.basic (.br 0)])
      (s,caller,[.local 1 f' [.label 1 [] ([.label 0 [] [internBuiltinLoopInstruction]] ++ toEList InternFallbackRepair.suffix)]]) := by
    simpa only [ReduceTuple,internBuiltinCode] using reduce_native_context
      (reduce_append (reduce_label_context branch 0) (toEList InternFallbackRepair.suffix)) caller 1
  have step2 : ReduceTuple
      (s,caller,[.local 1 f' [.label 1 [] ([.label 0 [] [internBuiltinLoopInstruction]] ++ toEList InternFallbackRepair.suffix)]])
      (s,caller,internBuiltinCode f' (toEList InternBody.builtinBody)) := by
    simpa only [ReduceTuple,internBuiltinCode] using reduce_native_context
      (reduce_append (reduce_label_context reopen 0) (toEList InternFallbackRepair.suffix)) caller 1
  exact ⟨_,BrowserRun.tail (BrowserRun.tail (intern_builtin_context run) (.internal step1)) (.internal step2)⟩

/-- A match returns through the original if, loop, block and function labels. -/
theorem intern_builtin_return (s : StoreRecord) (caller f : Frame) (symbol : I32)
    (rest : List AdministrativeInstruction) :
    Reduce s caller (internBuiltinCode f ([.label 0 [] [const32 symbol,.basic .return_]] ++ rest))
      s caller [const32 symbol] := by
  exact .simple (ReduceSimple.return_ 4
    (.rec_ [] 1 [] (.rec_ [] 0 [] (.rec_ [] 0 [internBuiltinLoopInstruction]
      (.rec_ [] 0 [] (.base [] []) rest) []) (toEList InternFallbackRepair.suffix)) [])
    (by simp [constList,isConst,const32]) rfl
    (by simp [internBuiltinCode,internBuiltinLoopLabel,lfilled,lfill,constList,const32]))

/-- When no builtin matches, execution reaches the original dynamic-name suffix. -/
theorem intern_builtin_finish (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (saved : f.locs[1]? = some (.int32 (BitVec.ofNat 32 12))) :
    ∃ actions, BrowserRun b actions ⟨s,caller,internBuiltinCode f (toEList InternBody.builtinBody),w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList InternFallbackRepair.suffix)]],w⟩ := by
  let rest := toEList (InternBody.builtinAddress ++ InternBody.check ++ InternBody.builtinAdvance)
  have done : ReduceTrans (s,f,toEList InternBody.builtinBody) (s,f,[.basic (.br 1)] ++ rest) := by
    simpa only [InternBody.builtinBody,toEList,List.map_append,List.append_assoc,rest] using
      reduceTrans_append (intern_builtin_done s f saved) rest
  obtain ⟨acts,run,_⟩ := browser_run_of_reduceTrans done b w
  have leave : Reduce s f [.label 0 [] [internBuiltinLoopLabel ([.basic (.br 1)] ++ rest)]] s f [] := by
    exact .simple (.br (vs := []) (n := 0) (es := []) 1
      (.rec_ [] 0 [internBuiltinLoopInstruction] (.base [] rest) []) rfl rfl
      (by simp [internBuiltinLoopLabel,lfilled,lfill,constList]))
  have leaveStep : ReduceTuple (s,caller,internBuiltinCode f ([.basic (.br 1)] ++ rest))
      (s,caller,[.local 1 f [.label 1 [] (toEList InternFallbackRepair.suffix)]]) := by
    simpa only [ReduceTuple,internBuiltinCode,List.nil_append] using
      reduce_native_context (reduce_append leave (toEList InternFallbackRepair.suffix)) caller 1
  exact ⟨_,BrowserRun.tail (intern_builtin_context run) (.internal leaveStep)⟩

/-- A matching actual conditional executes hit32 and prepares its native early return. -/
theorem intern_builtin_hit (b : HostBindings) (s : StoreRecord) (f caller : Frame) (inst : Instance)
    (m : Memory) (w : HostWorld) (scratch offset : Nat) (context : InternContext s inst m scratch)
    (instanceEq : f.inst = inst) (saved : f.locs[2]? = some (.int32 (BitVec.ofNat 32 offset))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,internBuiltinCode f ([.basic (.block (.result none) InternBody.hitReturn)] ++ toEList InternBody.builtinAdvance),w⟩
      ⟨s,caller,[const32 (BitVec.ofNat 32 offset)],hitWorld w 32⟩ := by
  let rest := toEList InternBody.builtinAdvance
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) InternBody.hitReturn)] ++ rest)
      (s,f,[.label 0 [] (toEList InternBody.hitReturn)] ++ rest) :=
    reduce_append (Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl) rest
  obtain ⟨entryActs,entryRun,_⟩ := browser_run_of_reduceTrans
    (.tail .refl enter : ReduceTrans _ _) b w
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w context.hitAddress 32
    (by rw [instanceEq]; exact context.hitBinding) context.hitClosure
  have read : ReduceTuple (s,f,[.basic (.getLocal 2),.basic .return_])
      (s,f,[const32 (BitVec.ofNat 32 offset),.basic .return_]) :=
    reduce_append (Reduce.getLocal saved) [.basic .return_]
  obtain ⟨readActs,readRun,_⟩ := browser_run_of_reduceTrans (.tail .refl read : ReduceTrans _ _) b (hitWorld w 32)
  have body : BrowserRun b (hitActs ++ readActs) ⟨s,f,toEList InternBody.hitReturn,w⟩
      ⟨s,f,[const32 (BitVec.ofNat 32 offset),.basic .return_],hitWorld w 32⟩ := by
    simpa only [InternBody.hitReturn,toEList,List.map_cons,List.map_nil,appendBrowserConfig,List.cons_append,List.nil_append,const32] using
      browser_run_trans (browser_run_append hit [.basic (.getLocal 2),.basic .return_]) readRun
  have nested := intern_builtin_context (caller := caller) (browser_run_append (browser_run_label body 0 []) rest)
  have prefixRun := browser_run_trans (intern_builtin_context (caller := caller) entryRun) nested
  have returned : ReduceTuple
      (s,caller,internBuiltinCode f ([.label 0 [] [const32 (BitVec.ofNat 32 offset),.basic .return_]] ++ rest))
      (s,caller,[const32 (BitVec.ofNat 32 offset)]) := by
    simpa only [ReduceTuple] using intern_builtin_return s caller f (BitVec.ofNat 32 offset) rest
  exact ⟨_,BrowserRun.tail prefixRun (.internal returned)⟩
end SectorLisp.WasmBridge.RepairedIntern
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_builtin_context
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_builtin_repeat
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_builtin_return
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_builtin_finish
#print axioms SectorLisp.WasmBridge.RepairedIntern.intern_builtin_hit
