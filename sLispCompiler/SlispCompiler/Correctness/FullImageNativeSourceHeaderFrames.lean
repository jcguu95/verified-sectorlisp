import SlispCompiler.Correctness.FullImageNativeSourceCdrGuardCpu
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- First guard memory is exactly the real saved-SI store. Source data/heap
frames can therefore be transported independently of either guard outcome. -/
theorem nativeSourceHeader5_memory_segments (head : Ptr) (st : State) :
    (nativeSourceHeader5 head st).memory=(nativeSourceCellAfterPush st).memory ∧
    (nativeSourceHeader5 head st).segments=st.segments ∧
    (nativeSourceHeader5 head st).regs .si=st.regs .ax := by
  have memory : (nativeSourceHeader5 head st).memory=(nativeSourceHeader4 head st).memory := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have segments : (nativeSourceHeader5 head st).segments=(nativeSourceHeader4 head st).segments := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have regs : (nativeSourceHeader5 head st).regs=(nativeSourceHeader4 head st).regs := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  refine ⟨?_,?_,?_⟩
  · rw [memory]
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setFlags,setIp]
  · rw [segments]
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellAfterPush,nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setFlags,setIp,storeWord,setMemory]
  · rw [regs]
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellAfterPush,nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setFlags,setIp,storeWord,setMemory,effectiveOffset]
/-- Actual two final header CPU instructions need no successful prior history
or common-state post as an input. Both code and the real stack word are retained. -/
theorem fullCompile_native_source_move_pop_cpu {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 (site+33)) :
    RuntimeCore.Steps 2 st (nativeSourceMovePop node st) ∧ CodeBytesLoaded image (nativeSourceMovePop node st) ∧
    (nativeSourceMovePop node st).ip=BitVec.ofNat 16 (site+37) ∧ (nativeSourceMovePop node st).regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
    (nativeSourceMovePop node st).regs .sp=st.regs .sp+2 ∧ (nativeSourceMovePop node st).regs .si=loadWord st .ss (st.regs .sp) := by
  obtain ⟨head,tail,cell,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound code found
  let afterMove := RuntimeCore.execute false (nativeSourceCellRejectTargetInstruction node) 3 st
  have move := nativeSourcePointer_move_cpu moved cs entry
  have moveIP : afterMove.ip=BitVec.ofNat 16 (site+36) := by
    change st.ip+3=BitVec.ofNat 16 (site+36);rw [entry];exact BitVec.ofNat_add_ofNat (site+33) 3
  have pop : RuntimeCore.Step afterMove (nativeSourceMovePop node st) := nativeSourceSi_pop_cpu popped cs moveIP
  have ip : (nativeSourceMovePop node st).ip=BitVec.ofNat 16 (site+37) := by
    change afterMove.ip+1=BitVec.ofNat 16 (site+37);rw [moveIP];exact BitVec.ofNat_add_ofNat (site+36) 1
  exact ⟨.succ move (.succ pop (.zero _)),code,ip,rfl,rfl,rfl⟩
end SlispCompiler.Correctness
