import SectorLispWasm.ScanControl

namespace SectorLisp.WasmBridge
open Wasm

/-- Full terminal scanner suffix: actual hit27, successful native require9 and length result. -/
theorem scan_finish_body (env : ReadKeyRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (length : I32)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (saved : f.locs[0]? = some (.int32 length)) (nonzero : length ≠ 0) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList ScanBody.finish,w⟩
      ⟨s,f,[const32 length],hitWorld w 27⟩ := by
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w env.hitAddress 27
    (by rw [instanceEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure)
  let rest : List AdministrativeInstruction :=
    [.basic (.getLocal 0),const32 9,const32 0,.basic (.call 5),.basic (.getLocal 0)]
  have args : ReduceTuple (s,f,rest)
      (s,f,[const32 length,const32 9,const32 0,.basic (.call 5),.basic (.getLocal 0)]) :=
    reduce_append (Reduce.getLocal saved) [const32 9,const32 0,.basic (.call 5),.basic (.getLocal 0)]
  have guardRun := reduceTrans_append
    (require_call_execution s f env.inst env.requireAddress length 9 0
      (by rw [instanceEq]; exact env.requireBinding) (by rw [funcs]; exact env.requireClosure) nonzero)
    [.basic (.getLocal 0)]
  have guardPath : ReduceTrans
      (s,f,[const32 length,const32 9,const32 0,.basic (.call 5),.basic (.getLocal 0)])
      (s,f,[.basic (.getLocal 0)]) := by
    simpa only [List.cons_append,List.nil_append] using guardRun
  have result : ReduceTuple (s,f,[.basic (.getLocal 0)]) (s,f,[const32 length]) := Reduce.getLocal saved
  have finish : ReduceTrans (s,f,rest) (s,f,[const32 length]) :=
    ((.tail .refl args : ReduceTrans (s,f,rest)
      (s,f,[const32 length,const32 9,const32 0,.basic (.call 5),.basic (.getLocal 0)])).trans guardPath).tail result
  obtain ⟨finishActs,finishRun,_⟩ := browser_run_of_reduceTrans finish b (hitWorld w 27)
  refine ⟨hitActs ++ finishActs,?_⟩
  simpa only [appendBrowserConfig,ScanBody.finish,toEList,List.map_cons,List.map_nil,rest,
    List.cons_append,List.nil_append,const32] using browser_run_trans (browser_run_append hit rest) finishRun

/-- Both actual terminal conditionals take their empty branch; no recursive call is assumed. -/
theorem scan_terminal_checks (s : StoreRecord) (f : Frame) (old key : I32)
    (savedOld : f.locs[1]? = some (.int32 old)) (savedKey : f.locs[2]? = some (.int32 key))
    (nonspace : 32 < old.toNat) (stop : scanContinue old key = false) :
    ReduceTrans (s,f,toEList (ScanBody.spaceCheck ++ ScanBody.continueCheck)) (s,f,[]) := by
  have space := scan_space_selection s f old savedOld
  have noSpace : ¬old.toNat ≤ 32 := by omega
  have first : ReduceTrans (s,f,toEList ScanBody.spaceCheck)
      (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [noSpace,ite_false] using space
  have empty : ReduceTrans (s,f,[.basic (.block (.result none) [])]) (s,f,[]) :=
    void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[]))
  have first' := first.trans empty
  have second : ReduceTrans (s,f,toEList ScanBody.continueCheck)
      (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [stop,Bool.false_eq_true,ite_false] using scan_continue_selection s f old key savedOld savedKey
  have second' := second.trans empty
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using
    (reduceTrans_append first' (toEList ScanBody.continueCheck)).trans second'

/-- Entire native terminal suffix, with the original function label and caller return. -/
theorem scan_terminal_suffix (env : ReadKeyRuntime) (b : HostBindings) (s : StoreRecord)
    (caller f : Frame) (w : HostWorld) (length old key : I32)
    (instanceEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (savedLength : f.locs[0]? = some (.int32 length))
    (savedOld : f.locs[1]? = some (.int32 old)) (savedKey : f.locs[2]? = some (.int32 key))
    (nonzero : length ≠ 0) (nonspace : 32 < old.toNat) (stop : scanContinue old key = false) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList (ScanBody.spaceCheck ++ ScanBody.continueCheck ++ ScanBody.finish))]],w⟩
      ⟨s,caller,[const32 length],hitWorld w 27⟩ := by
  have checks := reduceTrans_append (scan_terminal_checks s f old key savedOld savedKey nonspace stop)
    (toEList ScanBody.finish)
  have checked : ReduceTrans
      (s,f,toEList (ScanBody.spaceCheck ++ ScanBody.continueCheck ++ ScanBody.finish))
      (s,f,toEList ScanBody.finish) := by
    simpa only [toEList,List.map_append,List.nil_append] using checks
  obtain ⟨checkActs,checkRun,_⟩ := browser_run_of_reduceTrans checked b w
  obtain ⟨finishActs,finishRun⟩ := scan_finish_body env b s f w length instanceEq funcs savedLength nonzero
  have body := browser_run_trans checkRun finishRun
  have nested := browser_run_native (browser_run_label body 1 []) caller 1
  have closeLabel : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] [const32 length]]])
      (s,caller,[.local 1 f [const32 length]]) := Reduce.local (.simple (.labelConst rfl))
  have closeFrame : ReduceTuple (s,caller,[.local 1 f [const32 length]]) (s,caller,[const32 length]) :=
    .simple (.localConst rfl rfl)
  exact ⟨_,BrowserRun.tail (BrowserRun.tail nested (.internal closeLabel)) (.internal closeFrame)⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_finish_body
#print axioms SectorLisp.WasmBridge.scan_terminal_checks
#print axioms SectorLisp.WasmBridge.scan_terminal_suffix
