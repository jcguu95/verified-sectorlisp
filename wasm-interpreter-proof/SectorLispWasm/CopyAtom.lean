import SectorLispWasm.CopyBody
import SectorLispWasm.HostImports

namespace SectorLisp.WasmBridge
open Wasm

/-- Execute the actual atom test and select the original early-return block. -/
theorem copy_atom_check (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[2]? = some (.int32 p)) (atom : p.toNat < 32768) :
    ReduceTrans (s,f,toEList CopyBody.atomCheck)
      (s,f,[.basic (.block (.result none) CopyBody.atomBranch)]) := by
  let cmp : AdministrativeInstruction := .basic (.relop .i32 (.i (.lt .u)))
  let branch : AdministrativeInstruction := .basic (.if_ (.result none) CopyBody.atomBranch [])
  have h1 : ReduceTuple (s,f,toEList CopyBody.atomCheck) (s,f,[const32 p,const32 32768,cmp,branch]) := by
    simpa only [ReduceTuple,CopyBody.atomCheck,toEList,List.map_cons,List.map_nil,cmp,branch,const32,
      List.cons_append,List.nil_append] using reduce_append (Reduce.getLocal saved) [const32 32768,cmp,branch]
  have comparison : appRelop (.i (.lt .u)) (.int32 p) (.int32 32768) = true := by
    change decide (p.toNat < 32768) = true
    simp only [atom,decide_true]
  have h2 : ReduceTuple (s,f,[const32 p,const32 32768,cmp,branch]) (s,f,[const32 1,branch]) := by
    have base : Reduce s f [const32 p,const32 32768,cmp] s f
        [const32 (wasmBool (appRelop (.i (.lt .u)) (.int32 p) (.int32 32768)))] :=
      .simple (ReduceSimple.relop (v1 := .int32 p) (v2 := .int32 32768)
        (t := .i32) (op := .i (.lt .u)) rfl rfl rfl)
    have one : wasmBool true = (1 : I32) := by decide +kernel
    rw [comparison,one] at base
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using reduce_append base [branch]
  have h3 : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) CopyBody.atomBranch)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- The original hit(22) call returns before the saved pointer and explicit return instruction. -/
theorem copy_atom_branch (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld) (p : I32)
    (address : Nat) (saved : f.locs[2]? = some (.int32 p))
    (binding : f.inst.funcs[3]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList CopyBody.atomBranch,w⟩
      ⟨s,f,[const32 p,.basic .return_],{w with rules := if (22 : I32) ∈ w.rules then w.rules else 22::w.rules}⟩ := by
  obtain ⟨acts,hit⟩ := browser_hit_call b s f w address 22 binding closure
  have hit' := browser_run_append hit [.basic (.getLocal 2),.basic .return_]
  have read : ReduceTuple (s,f,[.basic (.getLocal 2),.basic .return_])
      (s,f,[const32 p,.basic .return_]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) [.basic .return_]
  refine ⟨acts ++ [.internal],?_⟩
  simpa only [appendBrowserConfig,CopyBody.atomBranch,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,const32] using BrowserRun.tail hit' (.internal read)

/-- Actual early return exits both the branch label and the function label. -/
theorem copy_atom_return (s : StoreRecord) (caller f : Frame) (p : I32)
    (rest : List AdministrativeInstruction) :
    Reduce s caller [.local 1 f [.label 1 [] ([.label 0 [] [const32 p,.basic .return_]] ++ rest)]]
      s caller [const32 p] := by
  apply Reduce.simple
  exact ReduceSimple.return_ 2 (.rec_ [] 1 [] (.rec_ [] 0 [] (.base [] []) rest) [])
    (by simp [constList,isConst,const32]) rfl (by simp [lfilled,lfill,constList,const32])

/-- The entire atom path after tick, including hit and early return through actual native labels. -/
theorem copy_atom_after_tick (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (p : I32) (address : Nat) (rest : List AdministrativeInstruction)
    (saved : f.locs[2]? = some (.int32 p)) (atom : p.toNat < 32768)
    (binding : f.inst.funcs[3]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList CopyBody.atomCheck ++ rest)]],w⟩
      ⟨s,caller,[const32 p],{w with rules := if (22 : I32) ∈ w.rules then w.rules else 22::w.rules}⟩ := by
  have check := reduceTrans_append (copy_atom_check s f p saved atom) rest
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans check b w
  have prepare := browser_run_native (browser_run_label pre 1 []) caller 1
  have prepare' : BrowserRun b preActs
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList CopyBody.atomCheck ++ rest)]],w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) CopyBody.atomBranch)] ++ rest)]],w⟩ := prepare
  have enter : Reduce s f [.basic (.block (.result none) CopyBody.atomBranch)]
      s f [.label 0 [] (toEList CopyBody.atomBranch)] :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have enterWrapped : Reduce s caller
      [.local 1 f [.label 1 [] ([.basic (.block (.result none) CopyBody.atomBranch)] ++ rest)]]
      s caller [.local 1 f [.label 1 [] ([.label 0 [] (toEList CopyBody.atomBranch)] ++ rest)]] :=
    Reduce.local (reduce_label_context (reduce_append enter rest) 1)
  obtain ⟨bodyActs,body⟩ := copy_atom_branch b s f w p address saved binding closure
  have bodyWrapped := browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have bodyWrapped' : BrowserRun b bodyActs
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList CopyBody.atomBranch)] ++ rest)]],w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] [const32 p,.basic .return_]] ++ rest)]],
        {w with rules := if (22 : I32) ∈ w.rules then w.rules else 22::w.rules}⟩ := bodyWrapped
  have prepared := BrowserRun.tail prepare' (.internal enterWrapped)
  have path := BrowserRun.tail (browser_run_trans prepared bodyWrapped')
    (.internal (copy_atom_return s caller f p rest))
  exact ⟨_,path⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_atom_check
#print axioms SectorLisp.WasmBridge.copy_atom_branch
#print axioms SectorLisp.WasmBridge.copy_atom_return

#print axioms SectorLisp.WasmBridge.copy_atom_after_tick
