import SlispCompiler.Correctness.FullImageNativeSourceNearJumpLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- The exact canonical JNE guard selects the actual E9 success or reject
slot. Both six-step CPU routes retain source code and saved SI. -/
theorem fullCompile_native_source_header6_cpu {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ss : st.segments .ss=0x7c0) (upper : (st.regs .sp-2).toNat+1<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps 6 st (setIp (nativeSourceHeader5 head st)
        (BitVec.ofNat 16 (if (nativeSourceHeader4 head st).flags.zero then site+18 else reject))) ∧
      CodeBytesLoaded image (setIp (nativeSourceHeader5 head st)
        (BitVec.ofNat 16 (if (nativeSourceHeader4 head st).flags.zero then site+18 else reject))) ∧
      (nativeSourceHeader5 head st).regs .sp=st.regs .sp-2 ∧
      loadWord (nativeSourceHeader5 head st) .ss ((nativeSourceHeader5 head st).regs .sp)=st.regs .si := by
  obtain ⟨head,tail,reject,cell,rejectFound,cpu,loaded,bound,sp,si,saved,matched,mismatched⟩ :=
    fullCompile_native_source_header5_cpu compiled nodeBound code cs ss upper found entry
  obtain ⟨otherHead,otherTail,actualReject,otherCell,actualFound,otherBound,skip,rejectCode⟩ :=
    fullCompile_native_source_near_jumps_loaded compiled nodeBound loaded found
  have same : actualReject=reject := by rw [rejectFound] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actualReject
  have cmpSegments : (nativeSourceHeader4 head st).segments=st.segments := by
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellAfterPush,
      nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp,setFlags,storeWord,setMemory]
  have branchSegments : (nativeSourceHeader5 head st).segments=(nativeSourceHeader4 head st).segments := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;>
      simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have finalCs : (nativeSourceHeader5 head st).segments .cs=BitVec.ofNat 16 image.executionSegment := by
    rw [branchSegments,cmpSegments];exact cs
  have step : RuntimeCore.Step (nativeSourceHeader5 head st) (setIp (nativeSourceHeader5 head st)
      (BitVec.ofNat 16 (if (nativeSourceHeader4 head st).flags.zero then site+18 else reject))) := by
    cases z : (nativeSourceHeader4 head st).flags.zero
    · exact fullImage_native_jump_target_cpu rejectCode finalCs bound (mismatched z)
    · exact fullImage_native_jump_target_cpu skip finalCs (by omega) (matched z)
  have whole := fullImageConsCpu_steps_trans cpu (.succ step (.zero _))
  exact ⟨head,tail,reject,cell,rejectFound,whole,loaded,sp,saved⟩
end SlispCompiler.Correctness
