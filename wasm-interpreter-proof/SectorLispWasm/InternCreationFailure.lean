import SectorLispWasm.InternCapacityFailure
import SectorLispWasm.InternNewEntry

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- The actual new-name suffix executes hit33 and computes its end, then either
capacity rejection reaches abort4. The copy loop and frontier update remain
suspended; the store, caller and exact hit world are retained. -/
theorem intern_creation_capacity_terminal (b : HostBindings) (s : StoreRecord)
    (caller f : Frame) (w : HostWorld) (offset length limit : Nat)
    (frontier atomGlobal : Global) (hitAddress requireAddress abortAddress : Nat)
    (saved : f.locs[0]?=some (.int32 (BitVec.ofNat 32 length))) (locals : 3<f.locs.length)
    (frontierBinding : f.inst.globs[2]?=some 2) (frontierLookup : s.globals[2]?=some frontier)
    (frontierValue : frontier.val=.int32 (BitVec.ofNat 32 offset))
    (atomBinding : f.inst.globs[6]?=some 6) (atomLookup : s.globals[6]?=some atomGlobal)
    (atomValue : atomGlobal.val=.int32 (BitVec.ofNat 32 limit))
    (hitBinding : f.inst.funcs[3]?=some hitAddress)
    (hitClosure : s.funcs[hitAddress]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (endFits : offset+length+1<4294967296) (limitFits : limit<4294967296)
    (failed : limit<offset+length+1 ∨ 32768<offset+length+1) :
    ∃ actions out hole, BrowserRun b actions
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList internNewSuffix)]],w⟩
      ⟨s,caller,out,hitWorld w 33⟩ ∧
      toVal out=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 3,.int32 0] hole) ∧
      ∀ later final, BrowserRun b later ⟨s,caller,out,hitWorld w 33⟩ final →
        later=[] ∧ final=⟨s,caller,out,hitWorld w 33⟩ := by
  let ready := internCreationFrame f offset length
  have readySaved : ready.locs[3]?=some (.int32 (BitVec.ofNat 32 (offset+length+1))) := by
    simpa only [ready,internCreationFrame,setLocalFrame,List.length_set] using
      List.getElem?_set_self (by simpa only [setLocalFrame,List.length_set] using locals :
        3<(setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))).locs.length)
  have abort := intern_capacity_failure s ready (offset+length+1) limit atomGlobal requireAddress abortAddress
    readySaved atomBinding atomLookup atomValue endFits limitFits failed
    requireBinding requireClosure abortBinding abortClosure
  have wrapped := (abort.append (toEList (InternBody.copyEntry++InternBody.copyLoop++InternBody.finish))).native caller 1
  obtain ⟨out,hole,path,pending⟩ := wrapped
  obtain ⟨entryActions,entry⟩ := intern_new_entry b s caller f w offset length frontier hitAddress saved locals
    frontierBinding frontierLookup frontierValue hitBinding hitClosure
  obtain ⟨abortActions,abortRun,_⟩ := browser_run_of_reduceTrans path b (hitWorld w 33)
  refine ⟨entryActions++abortActions,out,hole,?_,pending,?_⟩
  · apply browser_run_trans entry
    simpa only [ready,toEList,List.map_append,List.append_assoc] using abortRun
  · exact fun later final run => browser_abort_terminal b s caller (hitWorld w 33) out 3 0 hole pending run

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_creation_capacity_terminal
