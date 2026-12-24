import SectorLispWasm.ObjectCellComposition

namespace SectorLisp.WasmBridge
open Wasm

/-- Entire actual dotted output fragment, using a supplied native object34 child run.
The complete source induction still must supply the child and its post-state. -/
theorem list_dotted_composition (env : PutRuntime) (b : HostBindings) (s s' : StoreRecord) (f : Frame)
    (tail : I32) (middle out : AssemblyPrinter.PrintRegisters) (w w' : HostWorld)
    (childActs : List BrowserAction) (instEq : f.inst = env.inst)
    (funcs : s.funcs = env.funcs) (finalFuncs : s'.funcs = env.funcs)
    (savedTail : f.locs[4]? = some (.int32 tail))
    (savedMiddle : f.locs[5]? = some (.int32 (registerWord middle)))
    (noMutations : w.mutations = []) (finalMutations : w'.mutations = [])
    (outRoom : w.output.length+1 ≤ 262144) (eventRoom : w.events.length+1 ≤ 524288)
    (finalOutRoom : w'.output.length+1 ≤ 262144) (finalEventRoom : w'.events.length+1 ≤ 524288)
    (child : BrowserRun b childActs
      ⟨s,f,[const32 tail,const32 (registerWord (AssemblyPrinter.putCharacter middle 249)),.basic (.call 34)],
        characterWorld (hitWorld w 37) (extendedByte 249)⟩
      ⟨s',f,[const32 (registerWord out)],w'⟩) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList listDotted,w⟩
      ⟨s',f,[const32 (registerWord (AssemblyPrinter.putCharacter out 41))],characterWorld w' (extendedByte 41)⟩ := by
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w env.hitAddress 37
    (by rw [instEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure)
  have hitRest := browser_run_append hit
    (toEList [.getLocal 4,.getLocal 5,.const (.int32 249),.call 32,.call 34,.const (.int32 41),.call 32])
  obtain ⟨argActs,args,_⟩ := browser_run_of_reduceTrans
    (list_dotted_arguments s f tail (registerWord middle) savedTail savedMiddle) b (hitWorld w 37)
  obtain ⟨putActs,put⟩ := put_correct env b s f (hitWorld w 37) (registerWord middle) (extendedByte 249)
    instEq funcs noMutations outRoom eventRoom
  rw [put_registers_refine] at put
  have expanded := browser_run_append (browser_run_values put [.int32 tail])
    [.basic (.call 34),const32 41,.basic (.call 32)]
  have expanded' : BrowserRun b putActs
      ⟨s,f,[const32 tail,const32 (registerWord middle),const32 249,.basic (.call 32),
        .basic (.call 34),const32 41,.basic (.call 32)],hitWorld w 37⟩
      ⟨s,f,[const32 tail,const32 (registerWord (AssemblyPrinter.putCharacter middle 249)),
        .basic (.call 34),const32 41,.basic (.call 32)],characterWorld (hitWorld w 37) (extendedByte 249)⟩ := by
    simpa only [valuesBrowserConfig,appendBrowserConfig,vToEList,const32,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,extendedByte,BitVec.ofNat_eq_ofNat,BitVec.toNat_ofNat,Nat.reduceMod] using expanded
  obtain ⟨closeActs,close⟩ := put_correct env b s' f w' (registerWord out) (extendedByte 41)
    instEq finalFuncs finalMutations finalOutRoom finalEventRoom
  rw [put_registers_refine] at close
  have path := browser_run_trans (browser_run_trans (browser_run_trans
    (browser_run_trans hitRest args) expanded') (browser_run_append child [const32 41,.basic (.call 32)])) close
  refine ⟨hitActs ++ argActs ++ putActs ++ childActs ++ closeActs,?_⟩
  simpa only [appendBrowserConfig,listDotted,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,const32] using path

/-- Actual non-cell/non-NIL selection and normal native return after dotted output. -/
theorem list_dotted_suffix (env : PutRuntime) (b : HostBindings) (s s' : StoreRecord) (caller f : Frame)
    (tail : I32) (middle out : AssemblyPrinter.PrintRegisters) (w w' : HostWorld)
    (childActs : List BrowserAction) (instEq : f.inst = env.inst)
    (funcs : s.funcs = env.funcs) (finalFuncs : s'.funcs = env.funcs)
    (savedTail : f.locs[4]? = some (.int32 tail)) (atom : tail.toNat < 32768) (nonzero : tail ≠ BitVec.ofNat 32 0)
    (savedMiddle : f.locs[5]? = some (.int32 (registerWord middle)))
    (noMutations : w.mutations = []) (finalMutations : w'.mutations = [])
    (outRoom : w.output.length+1 ≤ 262144) (eventRoom : w.events.length+1 ≤ 524288)
    (finalOutRoom : w'.output.length+1 ≤ 262144) (finalEventRoom : w'.events.length+1 ≤ 524288)
    (child : BrowserRun b childActs
      ⟨s,f,[const32 tail,const32 (registerWord (AssemblyPrinter.putCharacter middle 249)),.basic (.call 34)],
        characterWorld (hitWorld w 37) (extendedByte 249)⟩
      ⟨s',f,[const32 (registerWord out)],w'⟩) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList (listConsCheck ++ listNilCheck ++ listDotted))]],w⟩
      ⟨s',caller,[const32 (registerWord (AssemblyPrinter.putCharacter out 41))],characterWorld w' (extendedByte 41)⟩ := by
  have cons := reduceTrans_append (list_cons_false s f tail savedTail atom) (toEList (listNilCheck ++ listDotted))
  have nilPath := reduceTrans_append (list_nil_false s f tail savedTail nonzero) (toEList listDotted)
  have selected : ReduceTrans (s,f,toEList (listConsCheck ++ listNilCheck ++ listDotted))
      (s,f,toEList listDotted) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc] using cons.trans nilPath
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans (reduceTrans_native_context selected caller 1) b w
  obtain ⟨bodyActs,body⟩ := list_dotted_composition env b s s' f tail middle out w w' childActs instEq funcs finalFuncs
    savedTail savedMiddle noMutations finalMutations outRoom eventRoom finalOutRoom finalEventRoom child
  have wrapped := browser_run_native (browser_run_label body 1 []) caller 1
  have finish : ReduceTuple
      (s',caller,[.local 1 f [.label 1 [] [const32 (registerWord (AssemblyPrinter.putCharacter out 41))]]])
      (s',caller,[.local 1 f [const32 (registerWord (AssemblyPrinter.putCharacter out 41))]]) :=
    Reduce.local (.simple (.labelConst rfl))
  have returnStep : ReduceTuple
      (s',caller,[.local 1 f [const32 (registerWord (AssemblyPrinter.putCharacter out 41))]])
      (s',caller,[const32 (registerWord (AssemblyPrinter.putCharacter out 41))]) := .simple (.localConst rfl rfl)
  exact ⟨_,BrowserRun.tail (BrowserRun.tail (browser_run_trans pre wrapped) (.internal finish)) (.internal returnStep)⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_dotted_composition
#print axioms SectorLisp.WasmBridge.list_dotted_suffix
