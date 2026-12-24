import SectorLispWasm.ListParts

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual hit35, saved-register read, full put32 and pending early return. -/
theorem list_nil_branch (env : PutRuntime) (b : HostBindings) (s : StoreRecord) (f : Frame)
    (w : HostWorld) (registers : AssemblyPrinter.PrintRegisters)
    (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[5]? = some (.int32 (registerWord registers)))
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+1 ≤ 262144) (eventRoom : w.events.length+1 ≤ 524288) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList listNilBranch,w⟩
      ⟨s,f,[const32 (registerWord (AssemblyPrinter.putCharacter registers 41)),.basic .return_],
        characterWorld (hitWorld w 35) (extendedByte 41)⟩ := by
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w env.hitAddress 35
    (by rw [instEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure)
  have hitRest := browser_run_append hit (toEList [.getLocal 5,.const (.int32 41),.call 32,.return_])
  obtain ⟨argActs,args,_⟩ := browser_run_of_reduceTrans
    (list_nil_arguments s f (registerWord registers) saved) b (hitWorld w 35)
  obtain ⟨putActs,put⟩ := put_correct env b s f (hitWorld w 35) (registerWord registers) (extendedByte 41)
    instEq funcs noMutations outputRoom eventRoom
  rw [put_registers_refine] at put
  have path := browser_run_trans (browser_run_trans hitRest args) (browser_run_append put [.basic .return_])
  refine ⟨hitActs ++ argActs ++ putActs,?_⟩
  simpa only [appendBrowserConfig,listNilBranch,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,extendedByte,const32] using path

/-- Full proper-tail suffix: real cell/NIL tests, hit35, closing put32 and native early return. -/
theorem list_nil_suffix (env : PutRuntime) (b : HostBindings) (s : StoreRecord) (caller f : Frame)
    (w : HostWorld) (registers : AssemblyPrinter.PrintRegisters)
    (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (nilTail : f.locs[4]? = some (.int32 (BitVec.ofNat 32 0)))
    (saved : f.locs[5]? = some (.int32 (registerWord registers)))
    (noMutations : w.mutations = [])
    (outputRoom : w.output.length+1 ≤ 262144) (eventRoom : w.events.length+1 ≤ 524288) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList (listConsCheck ++ listNilCheck ++ listDotted))]],w⟩
      ⟨s,caller,[const32 (registerWord (AssemblyPrinter.putCharacter registers 41))],
        characterWorld (hitWorld w 35) (extendedByte 41)⟩ := by
  have cons := reduceTrans_append (list_cons_false s f (BitVec.ofNat 32 0) nilTail (by decide))
    (toEList (listNilCheck ++ listDotted))
  have nilPath := reduceTrans_append (list_nil_check s f nilTail) (toEList listDotted)
  have selected : ReduceTrans (s,f,toEList (listConsCheck ++ listNilCheck ++ listDotted))
      (s,f,[.basic (.block (.result none) listNilBranch)] ++ toEList listDotted) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc] using cons.trans nilPath
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (reduceTrans_native_context selected caller 1) b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) listNilBranch)] ++ toEList listDotted)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList listNilBranch)] ++ toEList listDotted)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl) (toEList listDotted)) 1)
  obtain ⟨bodyActs,body⟩ := list_nil_branch env b s f w registers instEq funcs saved noMutations outputRoom eventRoom
  have wrapped := browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) (toEList listDotted)) 1 []) caller 1
  have wrapped' : BrowserRun b bodyActs
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList listNilBranch)] ++ toEList listDotted)]],w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 []
        [const32 (registerWord (AssemblyPrinter.putCharacter registers 41)),.basic .return_]] ++ toEList listDotted)]],
        characterWorld (hitWorld w 35) (extendedByte 41)⟩ := wrapped
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail pre (.internal enter)) wrapped')
    (.internal (copy_atom_return s caller f (registerWord (AssemblyPrinter.putCharacter registers 41))
      (toEList listDotted)))⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_nil_branch
#print axioms SectorLisp.WasmBridge.list_nil_suffix
