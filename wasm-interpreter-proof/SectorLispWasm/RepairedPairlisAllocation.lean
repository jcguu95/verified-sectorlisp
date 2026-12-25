import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedPairlisControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def pairlisAllocatedFrame (inst : Instance) (parameters arguments environment p ps q qs binding : Ptr) : Frame :=
  setLocalFrame (pairlisFieldsFrame inst parameters arguments environment p ps q qs) 7 (.int32 (runtimeWord binding))

/-- Read the two binding fields in the runtime's original argument order. -/
theorem pairlis_first_arguments (s : StoreRecord) (f : Frame) (p q : Ptr)
    (savedP : f.locs[3]?=some (.int32 (runtimeWord p))) (savedQ : f.locs[5]?=some (.int32 (runtimeWord q))) :
    ReduceTrans (s,f,toEList pairlisAllocFirst)
      (s,f,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)]) := by
  have head : ReduceTuple (s,f,toEList pairlisAllocFirst)
      (s,f,[const32 (runtimeWord p),.basic (.getLocal 5),.basic (.call 12)]) :=
    reduce_append (Reduce.getLocal savedP) [.basic (.getLocal 5),.basic (.call 12)]
  have tail : ReduceTuple (s,f,[const32 (runtimeWord p),.basic (.getLocal 5),.basic (.call 12)])
      (s,f,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)]) :=
    reduce_context (Reduce.getLocal savedQ) [const32 (runtimeWord p)] [.basic (.call 12)] rfl
  exact .tail (.tail .refl head) tail

/-- Save the newly allocated binding, then preserve both recursive tails below the
second alloc12 call's two arguments, exactly as the native stack evaluates them. -/
theorem pairlis_second_arguments (s : StoreRecord) (inst : Instance)
    (parameters arguments environment p ps q qs binding : Ptr) :
    ReduceTrans (s,pairlisFieldsFrame inst parameters arguments environment p ps q qs,
        [const32 (runtimeWord binding)]++toEList pairlisAllocRest)
      (s,pairlisAllocatedFrame inst parameters arguments environment p ps q qs binding,
        [const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord binding),
          const32 (runtimeWord environment),.basic (.call 12),.basic (.call 14)]) := by
  let f:=pairlisFieldsFrame inst parameters arguments environment p ps q qs
  let ready:=pairlisAllocatedFrame inst parameters arguments environment p ps q qs binding
  have save : ReduceTuple (s,f,[const32 (runtimeWord binding)]++toEList pairlisAllocRest)
      (s,ready,toEList [.getLocal 4,.getLocal 6,.getLocal 7,.getLocal 2,.call 12,.call 14]) := by
    simpa only [ReduceTuple,const32,pairlisAllocRest,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,ready,
      pairlisAllocatedFrame,f] using reduce_append
        (Reduce.setLocal (s:=s) (f:=f) (f':=ready) (i:=7) (v:=.int32 (runtimeWord binding)) rfl (by simp [f,pairlisFieldsFrame]) rfl)
        (toEList [.getLocal 4,.getLocal 6,.getLocal 7,.getLocal 2,.call 12,.call 14])
  have h4 : ready.locs[4]?=some (.int32 (runtimeWord ps)) := by simp [ready,pairlisAllocatedFrame,pairlisFieldsFrame,setLocalFrame]
  have h6 : ready.locs[6]?=some (.int32 (runtimeWord qs)) := by simp [ready,pairlisAllocatedFrame,pairlisFieldsFrame,setLocalFrame]
  have h7 : ready.locs[7]?=some (.int32 (runtimeWord binding)) := by simp [ready,pairlisAllocatedFrame,pairlisFieldsFrame,setLocalFrame]
  have h2 : ready.locs[2]?=some (.int32 (runtimeWord environment)) := by simp [ready,pairlisAllocatedFrame,pairlisFieldsFrame,setLocalFrame]
  have psRead : ReduceTuple (s,ready,toEList [.getLocal 4,.getLocal 6,.getLocal 7,.getLocal 2,.call 12,.call 14])
      (s,ready,[const32 (runtimeWord ps),.basic (.getLocal 6),.basic (.getLocal 7),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)]) :=
    reduce_append (Reduce.getLocal h4) [.basic (.getLocal 6),.basic (.getLocal 7),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)]
  have qsRead : ReduceTuple
      (s,ready,[const32 (runtimeWord ps),.basic (.getLocal 6),.basic (.getLocal 7),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)])
      (s,ready,[const32 (runtimeWord ps),const32 (runtimeWord qs),.basic (.getLocal 7),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)]) :=
    reduce_context (Reduce.getLocal h6) [const32 (runtimeWord ps)] [.basic (.getLocal 7),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)] rfl
  have bindingRead : ReduceTuple
      (s,ready,[const32 (runtimeWord ps),const32 (runtimeWord qs),.basic (.getLocal 7),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)])
      (s,ready,[const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord binding),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)]) :=
    reduce_context (Reduce.getLocal h7) [const32 (runtimeWord ps),const32 (runtimeWord qs)] [.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)] rfl
  have envRead : ReduceTuple
      (s,ready,[const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord binding),.basic (.getLocal 2),.basic (.call 12),.basic (.call 14)])
      (s,ready,[const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord binding),const32 (runtimeWord environment),.basic (.call 12),.basic (.call 14)]) :=
    reduce_context (Reduce.getLocal h2) [const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord binding)] [.basic (.call 12),.basic (.call 14)] rfl
  exact .tail (.tail (.tail (.tail (.tail .refl save) psRead) qsRead) bindingRead) envRead

/-- Both complete actual allocations and their saved locals reach the original recursive
call14. Source state is alloc(binding) then alloc(environment), with all common representations
and memory-growth resources derived, and no recursive-child execution assumed. -/
theorem pairlis_allocations (env : AssocRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : Lisp.State) (fuel finish : Nat) (steps cache pending : I32) (s : StoreRecord) (m : Memory) (w : HostWorld)
    (parameters arguments environment p ps q qs : Ptr) (dynamic : List (Nat × List X86.Byte))
    (state : ReadRuntimeState env.toReadRuntime st.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) s m)
    (memory : AssocMemory st.heap st.next m) (names : ReadMemory env.toReadRuntime st.heap st.next finish dynamic m)
    (pages : ScanMemory bounds m) (enough : 2≤fuel) (room : st.next+2≤env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (hp : Encodable p) (hq : Encodable q) (he : Encodable environment) :
    let out:=Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment
    ∃ actions s' m', BrowserRun b actions
      ⟨s,pairlisFieldsFrame env.inst parameters arguments environment p ps q qs,toEList (pairlisAllocFirst++pairlisAllocRest),w⟩
      ⟨s',pairlisAllocatedFrame env.inst parameters arguments environment p ps q qs (.cell st.next),
        [const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord (.cell (st.next+1))),.basic (.call 14)],w⟩ ∧
      ReadRuntimeState env.toReadRuntime out.next (fuel-2) finish (steps+2) cache pending (BitVec.ofNat 32 bounds.scratch) s' m' ∧
      AssocMemory out.heap out.next m' ∧ ReadMemory env.toReadRuntime out.heap out.next finish dynamic m' ∧
      ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧ Encodable (.cell (st.next+1)) ∧
      PairlisStoreFrame s s' ∧ ScanPreserves m m' 65536 := by
  dsimp only
  let f:=pairlisFieldsFrame env.inst parameters arguments environment p ps q qs
  let ready:=pairlisAllocatedFrame env.inst parameters arguments environment p ps q qs (.cell st.next)
  have firstArgs:=pairlis_first_arguments s f p q (by simp [f,pairlisFieldsFrame]) (by simp [f,pairlisFieldsFrame])
  obtain ⟨a1,s1,m1,alloc1,state1,memory1,names1,pages1,growth1,bindingEncoded,internal1,frame1,bytes1⟩:=
    pairlis_alloc_correct env bounds b st fuel finish steps cache pending s m f w dynamic p q state memory names pages
      (by omega) (by omega) layout rfl hp hq
  have save:=pairlis_second_arguments s1 env.inst parameters arguments environment p ps q qs (.cell st.next)
  obtain ⟨a2,s2,m2,alloc2,state2,memory2,names2,pages2,growth2,envEncoded,internal2,frame2,bytes2⟩:=
    pairlis_alloc_correct env bounds b (Lisp.alloc st p q) (fuel-1) finish (steps+1) cache pending s1 m1 ready w dynamic
      (.cell st.next) environment state1 memory1 names1 pages1 (by omega) (by dsimp only [Lisp.alloc]; omega)
      layout rfl bindingEncoded he
  have second:=reduceTrans_context internal2 [const32 (runtimeWord ps),const32 (runtimeWord qs)] [.basic (.call 14)] rfl
  have run:=((reduceTrans_append firstArgs (toEList pairlisAllocRest)).trans
    (reduceTrans_append internal1 (toEList pairlisAllocRest))).trans (save.trans second)
  have full : ReduceTrans (s,f,toEList (pairlisAllocFirst++pairlisAllocRest))
      (s2,ready,[const32 (runtimeWord ps),const32 (runtimeWord qs),const32 (runtimeWord (.cell (st.next+1))),.basic (.call 14)]) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.cons_append,List.nil_append,List.append_assoc,Lisp.alloc] using run
  obtain ⟨actions,browser,_⟩:=browser_run_of_reduceTrans full b w
  refine ⟨actions,s2,m2,browser,?_,memory2,names2,pages2,Nat.le_trans growth1 growth2,?_,frame1.trans frame2,bytes1.trans bytes2⟩
  · have fuelEq : fuel-1-1=fuel-2 := by omega
    have stepsEq : steps+1+1=steps+(2:I32) := by rw [BitVec.add_assoc]; rfl
    simpa only [fuelEq,stepsEq] using state2
  · simpa only [Lisp.alloc] using envEncoded

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_first_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_second_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_allocations
