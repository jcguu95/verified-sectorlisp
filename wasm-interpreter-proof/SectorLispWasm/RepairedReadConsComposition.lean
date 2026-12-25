import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadConsControl
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual cons continuation, with the head and tail runs as explicit mutual-induction duties.
The native allocation run, its source heap update and all return instructions are constructed here;
no allocation-callee correctness premise is assumed. This is not the complete mutual READ theorem. -/
theorem read_cons_composition (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    (s sHead sTail : StoreRecord) (f caller : Frame) (w wHead wTail : HostWorld)
    (length : I32) (head tail : Ptr) (headActions tailActions : List BrowserAction)
    (saved : f.locs[0]?=some (.int32 length)) (locals : 2<f.locs.length)
    (instanceEq : f.inst=env.inst)
    (hitClosure : s.funcs[env.hitAddress]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (headRun : BrowserRun b headActions
      ⟨s,f,[const32 length,.basic (.call 29)],hitWorld w 31⟩
      ⟨sHead,f,[const32 (runtimeWord head)],wHead⟩)
    (tailRun : BrowserRun b tailActions
      ⟨sHead,setLocalFrame f 1 (.int32 (runtimeWord head)),[.basic (.call 30)],wHead⟩
      ⟨sTail,setLocalFrame f 1 (.int32 (runtimeWord head)),[const32 (runtimeWord tail)],wTail⟩)
    (stTail : AssemblyReader.ReaderState) (mTail : Memory) (fuel : Nat) (steps : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : ReadRuntimeState env stTail.eval.data.next fuel stTail.finish steps
      (BitVec.ofNat 32 stTail.eval.cache.toNat) (extendedByte stTail.pending)
      (BitVec.ofNat 32 bounds.scratch) sTail mTail)
    (memory : ReaderMemory env stTail dynamic mTail) (scanMemory : ScanMemory bounds mTail)
    (positive : 0<fuel) (room : stTail.eval.data.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) :
    ∃ actions sFinal mFinal,
      BrowserRun b actions
        ⟨s,caller,[.local 1 f [.label 1 [] (toEList ReadBody.listCons)]],w⟩
        ⟨sFinal,caller,[const32 (runtimeWord (.cell stTail.eval.data.next))],wTail⟩ ∧
      ReadRuntimeState env (AssemblyReader.allocState stTail head tail).eval.data.next (fuel-1)
        (AssemblyReader.allocState stTail head tail).finish (steps+1)
        (BitVec.ofNat 32 (AssemblyReader.allocState stTail head tail).eval.cache.toNat)
        (extendedByte (AssemblyReader.allocState stTail head tail).pending)
        (BitVec.ofNat 32 bounds.scratch) sFinal mFinal ∧
      ReaderMemory env (AssemblyReader.allocState stTail head tail) dynamic mFinal ∧
      ScanMemory bounds mFinal ∧ lengthMem mTail≤lengthMem mFinal ∧ ReaderStoreFrame sTail sFinal ∧ ScanPreserves mTail mFinal stTail.finish := by
  let f1:=setLocalFrame f 1 (.int32 (runtimeWord head))
  let f2:=setLocalFrame f1 2 (.int32 (runtimeWord tail))
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 31
    (by rw [instanceEq]; exact env.hitBinding) hitClosure
  have readLength:=read_cons_head_arguments s f length saved
  obtain ⟨lengthActions,lengthRun,_⟩:=browser_run_of_reduceTrans (.tail .refl readLength : ReduceTrans _ _) b (hitWorld w 31)
  have headWithRest:=browser_run_append (browser_run_trans lengthRun headRun) (toEList readConsAfterHead)
  have headSave:=read_cons_save_head sHead f head (by omega)
  have throughHead:=BrowserRun.tail headWithRest (.internal headSave)
  have tailWithRest:=browser_run_append tailRun (toEList readConsAfterTail)
  have children:=browser_run_trans throughHead tailWithRest
  have head1 : f1.locs[1]?=some (.int32 (runtimeWord head)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self (l:=f.locs) (i:=1)
      (a:=.int32 (runtimeWord head)) (by omega)
  have locals1 : 2<f1.locs.length := by simpa only [f1,setLocalFrame,List.length_set] using locals
  have prepare:=read_cons_tail_arguments sTail f1 head tail head1 locals1
  obtain ⟨prepareActions,prepareRun,_⟩:=browser_run_of_reduceTrans prepare b wTail
  obtain ⟨allocActions,alloc,stateFinal,memoryFinal,scanFinal,capacity,allocFrame,allocBytes⟩:=reader_alloc_correct env bounds b
    stTail sTail f2 mTail wTail fuel steps dynamic head tail state memory scanMemory positive room layout
    (by simpa only [f2,f1,setLocalFrame] using instanceEq)
  have suffix:=browser_run_trans children (browser_run_trans prepareRun alloc)
  have hitWithRest:=browser_run_append hit (toEList [.getLocal 0,.call 29]++toEList readConsAfterHead)
  have body : BrowserRun b (hitActions++(lengthActions++headActions++[.internal]++tailActions++(prepareActions++allocActions)))
      ⟨s,f,toEList ReadBody.listCons,w⟩
      ⟨fullAllocStore sTail mTail stTail.eval.data.next (state.allocContext scanMemory positive room layout) head tail,f2,[const32 (runtimeWord (.cell stTail.eval.data.next))],wTail⟩ := by
    have full:=browser_run_trans hitWithRest suffix
    simpa only [read_cons_body_exact,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,appendBrowserConfig,const32,f1,f2] using full
  have returned:=browser_native_return b s _ caller f f2 w wTail _ _ _ body
  exact ⟨_,_,_,returned,stateFinal,memoryFinal,scanFinal,capacity,allocFrame,allocBytes⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_cons_composition
