import SectorLispWasm.CopyExactTicks

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Invert a successful SOURCE recursive copy into its two successful children
and exact parent result. This contains no machine successor or execution duty. -/
theorem copy_cons_result {src heap : Heap} {mark sourceFuel next index : Nat} {p q : Ptr} {r : CopyResult}
    (source : copy src mark (sourceFuel+1) heap next (.cell index)=some r)
    (newer : ¬index<mark) (found : src index=some (p,q)) :
    ∃ rp rq, copy src mark sourceFuel heap next p=some rp ∧
      copy src mark sourceFuel rp.heap rp.next q=some rq ∧
      r=⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ := by
  cases first : copy src mark sourceFuel heap next p with
  | none => simp [copy,newer,found,first] at source
  | some rp =>
    cases second : copy src mark sourceFuel rp.heap rp.next q with
    | none => simp [copy,newer,found,first,second] at source
    | some rq =>
      by_cases ready : rq.heap rq.next=none ∧ mark≤rq.next
      · simp only [copy,if_neg newer,found,first,second,if_pos ready,Option.some.injEq] at source
        exact ⟨rp,rq,rfl,second,source.symm⟩
      · simp [copy,newer,found,first,second,ready] at source

/-- Construct EVERY actual copier child/allocation using the EXACT cost of the
successful SOURCE copy, including early old-pointer returns. The source result
determines all child budgets; no recursive callee execution is assumed. -/
theorem copy_correct_source_budget {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    (represented : Represents src p v) (validSource : CopySourceValid src base)
    (valid : CopyPtrValid base p) (heap : Heap) (next fuel : Nat) (steps : I32)
    (s : StoreRecord) (m : Memory) (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (sourceFuel : Nat) (depth : v.depth < sourceFuel)
    (expected : CopyResult) (sourceRun : copy src mark sourceFuel heap next p=some expected)
    (budget : 1+3*(expected.next-next) ≤ fuel) (space : next+v.cells ≤ env.limit)
    (b : HostBindings) (caller : Frame) (sameInstance : caller.inst = env.inst) (world : HostWorld) :
    ∃ r : CopyResult, ∃ used : Nat, ∃ s' : StoreRecord, ∃ m' : Memory, ∃ w' : HostWorld, ∃ acts,
      copy src mark sourceFuel heap next p = some r ∧
      BrowserRun b acts
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
          const32 (runtimeWord p),.basic (.call 15)],world⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark base) r.root))],w'⟩ ∧
      CopyRuntimeState env src r.heap mark base r.next (fuel-used)
        (steps+BitVec.ofNat 32 used) s' m' ∧
      1 ≤ used ∧ used ≤ 3*v.cells+1 ∧ next ≤ r.next ∧ r.next ≤ next+v.cells ∧ used=1+3*(r.next-next) ∧ PairlisStoreFrame s s' ∧ lengthMem m≤lengthMem m' ∧ ScanPreserves m m' 65536 ∧ EvaluationEffects world w' [] := by
  induction represented generalizing heap next fuel steps s m sourceFuel caller world expected with
  | atom atom =>
    cases sourceFuel with
    | zero => simp [Value.depth] at depth
    | succ sf =>
      have positive : 0 < fuel := by omega
      obtain ⟨⟨acts,run⟩,post⟩ := state.atomExecution positive b caller sameInstance world atom valid
      refine ⟨⟨heap,next,.atom atom⟩,1,copyTickStore env s fuel steps,m,
        {world with rules := if (22 : I32) ∈ world.rules then world.rules else 22::world.rules},acts,rfl,?_,?_,by omega,?_,Nat.le_refl next,?_⟩
      · simpa only [mapPtr] using run
      · simpa only [BitVec.ofNat_eq_ofNat,BitVec.ofNat_one] using post
      · simp [Value.cells]
      · refine ⟨?_,?_,copy_tick_global_frame env s fuel steps,Nat.le_refl _,ScanPreserves.refl m 65536,EvaluationEffects.hit world 22⟩
        · simp [Value.cells]
        · simp
  | @cons index p q x y found hp hq ihp ihq =>
    cases sourceFuel with
    | zero => simp [Value.depth] at depth
    | succ sf =>
      have positive : 0 < fuel := by omega
      by_cases old : index < mark
      · obtain ⟨⟨acts,run⟩,post⟩ := state.oldExecution positive b caller sameInstance world index old
        refine ⟨⟨heap,next,.cell index⟩,1,copyTickStore env s fuel steps,m,
          {world with rules := if (23 : I32) ∈ world.rules then world.rules else 23::world.rules},acts,?_,?_,?_,by omega,?_,Nat.le_refl next,?_⟩
        · simp [copy,old]
        · simpa only [mapPtr,C.renumber,ite_eq_left old] using run
        · simpa only [BitVec.ofNat_eq_ofNat,BitVec.ofNat_one] using post
        · omega
        · constructor
          · change next ≤ next+(Value.cons x y).cells
            omega
          · exact ⟨by simp,copy_tick_global_frame env s fuel steps,Nat.le_refl _,ScanPreserves.refl m 65536,EvaluationEffects.hit world 23⟩
      · have children := validSource index p q found
        have source : index < base := children.1
        have hfx : x.depth < sf := by
          have hm := Nat.le_max_left x.depth y.depth
          simp only [Value.depth] at depth
          omega
        have hfy : y.depth < sf := by
          have hm := Nat.le_max_right x.depth y.depth
          simp only [Value.depth] at depth
          omega
        have sizes : (Value.cons x y).cells = x.cells+y.cells+1 := rfl
        obtain ⟨expectedP,expectedQ,sourceP,sourceQ,sourceResult⟩:=copy_cons_result sourceRun old found
        have sourceOrder : mark≤next := by have a:=state.order; have c:=state.lower; omega
        obtain ⟨sourceLowerP,sourceUpperP,sourceFreshP⟩:=source_copy_bounds src heap mark next sf p x
          expectedP hp state.fresh sourceOrder hfx sourceP
        obtain ⟨sourceLowerQ,sourceUpperQ,sourceFreshQ⟩:=source_copy_bounds src expectedP.heap mark expectedP.next sf q y
          expectedQ hq sourceFreshP (by omega) hfy sourceQ
        have sourceNext : expected.next=expectedQ.next+1 := by rw [sourceResult]
        obtain ⟨⟨prefixActs,prefixRun⟩,ticked⟩ := state.recursiveEntry positive b caller sameInstance world
          index p q (by omega) source found
        let f := copyReadyFrame (copyCallFrame env.inst (BitVec.ofNat 32 mark)
          (BitVec.ofNat 32 base) (runtimeWord (.cell index))) index p q
        let w0 : HostWorld := {world with rules := if (24 : I32) ∈ world.rules then world.rules else 24::world.rules}
        have fInstance : f.inst = env.inst := rfl
        have localCount : 7 < f.locs.length := by
          simp [f,copyReadyFrame,copyFieldsFrame,setLocalFrame,copyCallFrame,nZeros]
        obtain ⟨marker,limit,head,tail⟩ := copy_ready_locals
          (copyCallFrame env.inst (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base) (runtimeWord (.cell index)))
          index p q (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base)
          (by simp [copyCallFrame]) (by simp [copyCallFrame]) (by simp [copyCallFrame,nZeros])
        obtain ⟨rp,up,sp,mp,wp,ap,copyP,callP,stateP,upPositive,upBound,npLower,npBound,ticksP,frameP,growthP,bytesP,effectsP⟩ :=
          ihp children.2.1 heap next (fuel-1) (steps+1) (copyTickStore env s fuel steps) m ticked sf hfx expectedP sourceP
            (by omega) (by rw [sizes] at space; omega) f fInstance w0
        have sameP : expectedP=rp := Option.some.inj (sourceP.symm.trans copyP)
        subst expectedP
        let pr := mapPtr (C.renumber mark base) rp.root
        let f1 := setLocalFrame f 5 (.int32 (runtimeWord pr))
        have f1Instance : f1.inst = env.inst := rfl
        obtain ⟨rq,uq,sq,mq,wq,aq,copyQ,callQ,stateQ,uqPositive,uqBound,nqLower,nqBound,ticksQ,frameQ,growthQ,bytesQ,effectsQ⟩ :=
          ihq children.2.2 rp.heap rp.next (fuel-1-up) (steps+1+BitVec.ofNat 32 up) sp mp stateP sf hfy expectedQ sourceQ
            (by omega) (by rw [sizes] at space; omega) f1 f1Instance wp
        have sameQ : expectedQ=rq := Option.some.inj (sourceQ.symm.trans copyQ)
        subst expectedQ
        have lastFuel : 0 < fuel-1-up-uq := by omega
        have lastRoom : rq.next < env.limit := by rw [sizes] at space; omega
        obtain ⟨⟨suffixActs,suffix⟩,post⟩ := stateQ.recursiveSuffix lastFuel lastRoom
          b (copyTickStore env s fuel steps) sp f.locs w0 wp wq ap aq p q rp.root rq.root
          marker limit head tail localCount callP callQ
        let ctx := stateQ.allocContext lastFuel lastRoom
        let qr := mapPtr (C.renumber mark base) rq.root
        let result : CopyResult := ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩
        let used := 1+up+uq+1
        have endState : CopyRuntimeState env src result.heap mark base result.next
            (fuel-used) (steps+BitVec.ofNat 32 used)
            (fullAllocStore sq mq rq.next ctx pr qr)
            (cellMemory (ensuredMemory mq (allocEnd rq.next)) rq.next pr qr) := by
          simpa [result,used,Nat.sub_sub,Nat.add_assoc,BitVec.ofNat_add,
            BitVec.add_assoc,ctx,pr,qr] using post
        have suffix' : BrowserRun b suffixActs
            ⟨copyTickStore env s fuel steps,f,toEList (CopyBody.recurseCode.drop 20),w0⟩
            ⟨fullAllocStore sq mq rq.next ctx pr qr,
              setLocalFrame (copyAfterCallsFrame f pr qr) 7 (.int32 (BitVec.ofNat 32 rq.next)),
              [const32 (runtimeWord (mapPtr (C.renumber mark base) result.root))],wq⟩ := by
          have frame : (⟨f.locs,env.inst⟩ : Frame) = f := by
            simpa only [fInstance] using (show (⟨f.locs,f.inst⟩ : Frame) = f from rfl)
          simpa only [frame,result] using suffix
        have returned := browser_native_return b (copyTickStore env s fuel steps)
          (fullAllocStore sq mq rq.next ctx pr qr) caller f
          (setLocalFrame (copyAfterCallsFrame f pr qr) 7 (.int32 (BitVec.ofNat 32 rq.next)))
          w0 wq suffixActs (toEList (CopyBody.recurseCode.drop 20))
          (runtimeWord (mapPtr (C.renumber mark base) result.root)) suffix'
        have whole := browser_run_trans prefixRun returned
        refine ⟨result,used,_,_,wq,_,?_,whole,endState,?_,?_,?_,?_⟩
        · have fresh : rq.heap rq.next = none := stateQ.fresh _ (Nat.le_refl _)
          have order : mark ≤ rq.next := by have a := state.order; have c := stateQ.lower; omega
          simp [copy,old,found,copyP,copyQ,fresh,order,result]
        · dsimp [used]; omega
        · rw [sizes]; dsimp [used]; omega
        · dsimp [result]; omega
        · constructor
          · rw [sizes]; dsimp [result]; omega
          · refine ⟨?_,?_,?_,?_,?_⟩
            · dsimp [used,result]; omega
            · have allocated:=pairlis_allocation_frame sq env.inst mq rq.next ctx pr qr rfl rfl rfl
              exact (copy_tick_global_frame env s fuel steps).trans (frameP.trans (frameQ.trans allocated))
            · exact Nat.le_trans growthP (Nat.le_trans growthQ (copy_allocation_byte_frame stateQ lastRoom pr qr).2)
            · exact bytesP.trans (bytesQ.trans (copy_allocation_byte_frame stateQ lastRoom pr qr).1)
            · simpa only [List.nil_append] using (EvaluationEffects.hit world 24).trans (effectsP.trans effectsQ)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_cons_result
#print axioms SectorLisp.WasmBridge.copy_correct_source_budget
