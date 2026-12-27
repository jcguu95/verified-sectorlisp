import SectorLispWasm.CopySourcePeakBudget
import SectorLispWasm.RepairedRawCopySourceBounds

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Construct native15 directly from finite executable source copy. Only
    stored source-cell domains and field encodings are required, not global
    child liveness, heap ordering or a represented tree. Source recursion fuel
    selects the finite execution; exact allocation growth determines machine ticks. -/
theorem raw_copy_source_correct {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr}
    (sourceFields : ∀ index head tail, src index=some (head,tail) →
      index<base ∧ Encodable head ∧ Encodable tail)
    (valid : Encodable p) (heap : Heap) (next fuel : Nat) (steps : I32)
    (s : StoreRecord) (m : Memory) (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (sourceFuel : Nat) (expected : CopyResult) (sourceRun : copy src mark sourceFuel heap next p=some expected)
    (budget : 1+3*(expected.next-next)≤fuel) (space : expected.next≤env.limit)
    (b : HostBindings) (caller : Frame) (sameInstance : caller.inst=env.inst) (world : HostWorld) :
    ∃ r : CopyResult, ∃ used : Nat, ∃ s' : StoreRecord, ∃ m' : Memory, ∃ w' : HostWorld, ∃ acts,
      copy src mark sourceFuel heap next p=some r ∧
      BrowserRun b acts
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
          const32 (runtimeWord p),.basic (.call 15)],world⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark base) r.root))],w'⟩ ∧
      CopyRuntimeState env src r.heap mark base r.next (fuel-used)
        (steps+BitVec.ofNat 32 used) s' m' ∧
      1≤used ∧ next≤r.next ∧ used=1+3*(r.next-next) ∧ PairlisStoreFrame s s' ∧
      lengthMem m≤lengthMem m' ∧ ScanPreserves m m' 65536 ∧ EvaluationEffects world w' [] := by
  induction sourceFuel generalizing p heap next fuel steps s m caller world expected with
  | zero => simp [copy] at sourceRun
  | succ sf ih =>
    have positive : 0<fuel := by omega
    cases p with
    | atom atom =>
      obtain ⟨⟨acts,run⟩,post⟩:=state.atomExecution positive b caller sameInstance world atom valid
      refine ⟨⟨heap,next,.atom atom⟩,1,copyTickStore env s fuel steps,m,
        {world with rules:=if (22:I32)∈world.rules then world.rules else 22::world.rules},acts,
        rfl,?_,?_,by omega,Nat.le_refl next,by simp,
        copy_tick_global_frame env s fuel steps,Nat.le_refl _,ScanPreserves.refl m 65536,EvaluationEffects.hit world 22⟩
      · simpa only [mapPtr] using run
      · simpa only [BitVec.ofNat_eq_ofNat,BitVec.ofNat_one] using post
    | cell index =>
      by_cases old : index<mark
      · obtain ⟨⟨acts,run⟩,post⟩:=state.oldExecution positive b caller sameInstance world index old
        refine ⟨⟨heap,next,.cell index⟩,1,copyTickStore env s fuel steps,m,
          {world with rules:=if (23:I32)∈world.rules then world.rules else 23::world.rules},acts,
          ?_,?_,?_,by omega,Nat.le_refl next,by simp,
          copy_tick_global_frame env s fuel steps,Nat.le_refl _,ScanPreserves.refl m 65536,EvaluationEffects.hit world 23⟩
        · simp [copy,old]
        · simpa only [mapPtr,C.renumber,ite_eq_left old] using run
        · simpa only [BitVec.ofNat_eq_ofNat,BitVec.ofNat_one] using post
      · cases found : src index with
        | none => simp [copy,old,found] at sourceRun
        | some pair =>
          rcases pair with ⟨p,q⟩
          have children:=sourceFields index p q found
          have source : index<base := children.1
          obtain ⟨expectedP,expectedQ,sourceP,sourceQ,sourceResult⟩:=copy_cons_result sourceRun old found
          have lowerP:=(raw_copy_source_ticks sourceP).1
          have lowerQ:=(raw_copy_source_ticks sourceQ).1
          have sourceNext : expected.next=expectedQ.next+1 := by rw [sourceResult]
          obtain ⟨⟨prefixActs,prefixRun⟩,ticked⟩:=state.recursiveEntry positive b caller sameInstance world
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
          obtain ⟨rp,up,sp,mp,wp,ap,copyP,callP,stateP,upPositive,npLower,ticksP,frameP,growthP,bytesP,effectsP⟩ :=
            ih (p:=p) (heap:=heap) (next:=next) (fuel:=fuel-1) (steps:=steps+1)
              (s:=copyTickStore env s fuel steps) (m:=m) (expected:=expectedP) (caller:=f) (world:=w0)
              children.2.1 ticked sourceP (by omega) (by omega) fInstance
          have sameP : expectedP=rp := Option.some.inj (sourceP.symm.trans copyP)
          subst expectedP
          let pr := mapPtr (C.renumber mark base) rp.root
          let f1 := setLocalFrame f 5 (.int32 (runtimeWord pr))
          have f1Instance : f1.inst = env.inst := rfl
          obtain ⟨rq,uq,sq,mq,wq,aq,copyQ,callQ,stateQ,uqPositive,nqLower,ticksQ,frameQ,growthQ,bytesQ,effectsQ⟩ :=
            ih (p:=q) (heap:=rp.heap) (next:=rp.next) (fuel:=fuel-1-up)
              (steps:=steps+1+BitVec.ofNat 32 up) (s:=sp) (m:=mp) (expected:=expectedQ) (caller:=f1) (world:=wp)
              children.2.2 stateP sourceQ (by omega) (by omega) f1Instance
          have sameQ : expectedQ=rq := Option.some.inj (sourceQ.symm.trans copyQ)
          subst expectedQ
          have lastFuel : 0 < fuel-1-up-uq := by omega
          have lastRoom : rq.next < env.limit := by omega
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
          refine ⟨result,used,_,_,wq,_,?_,whole,endState,?_,?_,?_,?_,?_,?_,?_⟩
          · have fresh : rq.heap rq.next=none := stateQ.fresh _ (Nat.le_refl _)
            have order : mark≤rq.next := by have a:=state.order;have c:=stateQ.lower;omega
            simp [copy,old,found,copyP,copyQ,fresh,order,result]
          · dsimp [used];omega
          · dsimp [result];omega
          · dsimp [used,result];omega
          · have allocated:=pairlis_allocation_frame sq env.inst mq rq.next ctx pr qr rfl rfl rfl
            exact (copy_tick_global_frame env s fuel steps).trans (frameP.trans (frameQ.trans allocated))
          · exact Nat.le_trans growthP (Nat.le_trans growthQ (copy_allocation_byte_frame stateQ lastRoom pr qr).2)
          · exact bytesP.trans (bytesQ.trans (copy_allocation_byte_frame stateQ lastRoom pr qr).1)
          · simpa only [List.nil_append] using (EvaluationEffects.hit world 24).trans (effectsP.trans effectsQ)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_copy_source_correct
