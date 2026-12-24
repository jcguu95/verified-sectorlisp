import SectorLispWasm.InternNewEntry

namespace SectorLisp.WasmBridge
open Wasm

/-- Complete actual creation suffix, including hit33/end computation, guard and native return. -/
theorem intern_creation_correct (b : HostBindings) (s : StoreRecord) (caller f : Frame) (m : Memory) (w : HostWorld)
    (offset scratch limit : Nat) (token : List X86.Byte) (frontier scratchGlobal atomGlobal : Global)
    (hitAddress requireAddress : Nat)
    (savedLength : f.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length))) (locals : 3 < f.locs.length)
    (frontierBinding : f.inst.globs[2]? = some 2) (frontierLookup : s.globals[2]? = some frontier)
    (frontierValue : frontier.val = .int32 (BitVec.ofNat 32 offset))
    (scratchBinding : f.inst.globs[9]? = some 9) (scratchLookup : s.globals[9]? = some scratchGlobal)
    (scratchValue : scratchGlobal.val = .int32 (BitVec.ofNat 32 scratch))
    (atomBinding : f.inst.globs[6]? = some 6) (atomLookup : s.globals[6]? = some atomGlobal)
    (atomValue : atomGlobal.val = .int32 (BitVec.ofNat 32 limit))
    (hitBinding : f.inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (memoryBinding : f.inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (stored : TokenStored m scratch token) (limitFits : limit < 4294967296)
    (capacity : offset+token.length+1 ≤ limit) (atom : offset+token.length+1 ≤ 32768)
    (sourceFits : scratch+token.length < 4294967296) (room : offset+token.length+1 ≤ lengthMem m)
    (disjoint : offset+token.length+1 ≤ scratch) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList internNewSuffix)]],w⟩
      ⟨writeGlobal (internMemoryStore s (internCreatedMemory m offset token)) 2 frontier
        (.int32 (BitVec.ofNat 32 (offset+token.length+1))),caller,[const32 (BitVec.ofNat 32 offset)],hitWorld w 33⟩ := by
  let ready := internCreationFrame f offset token.length
  let copyReady := setLocalFrame ready 1 (.int32 (BitVec.ofNat 32 0))
  obtain ⟨entryActions,entry⟩ := intern_new_entry b s caller f w offset token.length frontier hitAddress savedLength locals
    frontierBinding frontierLookup frontierValue hitBinding hitClosure
  have readyLength : ready.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length)) := by
    simpa only [ready,internCreationFrame,setLocalFrame_other _ 3 0 _ (by decide),
      setLocalFrame_other _ 2 0 _ (by decide)] using savedLength
  have readyOffset : ready.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
    change (setLocalFrame (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))) 3
      (.int32 (BitVec.ofNat 32 (offset+token.length+1)))).locs[2]? = _
    rw [setLocalFrame_other _ 3 2 _ (by decide)]
    exact List.getElem?_set_self (i := 2) (by omega)
  have readyEnd : ready.locs[3]? = some (.int32 (BitVec.ofNat 32 (offset+token.length+1))) := by
    simpa only [ready,internCreationFrame,setLocalFrame] using
      List.getElem?_set_self (l := (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))).locs) (i := 3)
        (a := .int32 (BitVec.ofNat 32 (offset+token.length+1))) (by simpa [setLocalFrame] using locals)
  have guard := intern_capacity_correct s ready (offset+token.length+1) limit atomGlobal requireAddress readyEnd atomBinding atomLookup
    atomValue limitFits capacity atom requireBinding requireClosure
  have init : ReduceTrans (s,ready,toEList InternBody.copyEntry) (s,copyReady,[]) := by
    have put : ReduceTuple (s,ready,toEList InternBody.copyEntry) (s,copyReady,[]) :=
      Reduce.setLocal rfl (by simpa [ready,internCreationFrame,setLocalFrame] using (show 1<f.locs.length by omega)) rfl
    exact .tail .refl put
  have prepare : ReduceTrans (s,ready,toEList (InternBody.capacity ++ InternBody.copyEntry ++ InternBody.copyLoop ++ InternBody.finish))
      (s,copyReady,toEList (InternBody.copyLoop ++ InternBody.finish)) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,List.nil_append] using
      (reduceTrans_append guard (toEList (InternBody.copyEntry ++ InternBody.copyLoop ++ InternBody.finish))).trans
        (reduceTrans_append init (toEList (InternBody.copyLoop ++ InternBody.finish)))
  have prepared := reduceTrans_native_context prepare caller 1
  have copyLength : copyReady.locs[0]? = some (.int32 (BitVec.ofNat 32 token.length)) := by
    simpa only [copyReady,setLocalFrame_other _ 1 0 _ (by decide)] using readyLength
  have copyOffset : copyReady.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
    simpa only [copyReady,setLocalFrame_other _ 1 2 _ (by decide)] using readyOffset
  have copyEnd : copyReady.locs[3]? = some (.int32 (BitVec.ofNat 32 (offset+token.length+1))) := by
    simpa only [copyReady,setLocalFrame_other _ 1 3 _ (by decide)] using readyEnd
  have copyI : copyReady.locs[1]? = some (.int32 (BitVec.ofNat 32 0)) := by
    simpa only [copyReady,setLocalFrame] using List.getElem?_set_self
      (l := ready.locs) (i := 1) (a := .int32 (BitVec.ofNat 32 0))
      (by simpa [ready,internCreationFrame,setLocalFrame] using (show 1<f.locs.length by omega))
  have tailRun := intern_new_tail_correct s caller copyReady m offset scratch token scratchGlobal frontier copyOffset copyI
    copyLength copyEnd (by simpa [copyReady,ready,internCreationFrame,setLocalFrame] using (show 2<f.locs.length by omega))
    scratchBinding scratchLookup scratchValue memoryBinding memoryLookup frontierBinding frontierLookup stored
    (by omega) sourceFits room disjoint
  obtain ⟨finishActions,finish,_⟩ := browser_run_of_reduceTrans (prepared.trans tailRun) b (hitWorld w 33)
  exact ⟨entryActions ++ finishActions,browser_run_trans entry finish⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_creation_correct
