import SlispCompiler.Correctness.FullImageNativeSourceHeaderCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Canonical actual PUSH SI/MOV SI,AX/LOAD/CMP/JNE prefix. The assembler's
JNE selects the near success-skip or reject-jump slots, without assuming flags. -/
def nativeSourceHeader2 (st : State) : State := RuntimeCore.execute false nativeSourceCellMovInstruction 2 (nativeSourceCellAfterPush st)
def nativeSourceHeader3 (st : State) : State := RuntimeCore.execute false nativeSourceCellLoadInstruction 4 (nativeSourceHeader2 st)
def nativeSourceHeader4 (head : Ptr) (st : State) : State := RuntimeCore.execute false (nativeSourceCellCmpInstruction head) 3 (nativeSourceHeader3 st)
def nativeSourceHeader5 (head : Ptr) (st : State) : State := RuntimeCore.execute false nativeSourceCellRejectBranchInstruction 2 (nativeSourceHeader4 head st)
/-- Compiler-derived source node bytes construct the complete canonical
five-step CPU prefix for every bounded static member. The old saved-SI store
preserves native code; later instructions are memory-readonly. -/
theorem fullCompile_native_source_header5_cpu {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (codeLoaded : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ss : st.segments .ss=0x7c0) (upper : (st.regs .sp-2).toNat+1<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps 5 st (nativeSourceHeader5 head st) ∧
      CodeBytesLoaded image (nativeSourceHeader5 head st) ∧ site+18≤65536 ∧
      (nativeSourceHeader5 head st).regs .sp=st.regs .sp-2 ∧
      (nativeSourceHeader5 head st).regs .si=st.regs .ax ∧
      loadWord (nativeSourceHeader5 head st) .ss ((nativeSourceHeader5 head st).regs .sp)=st.regs .si ∧
      ((nativeSourceHeader4 head st).flags.zero=true → (nativeSourceHeader5 head st).ip=BitVec.ofNat 16 (site+12)) ∧
      ((nativeSourceHeader4 head st).flags.zero=false → (nativeSourceHeader5 head st).ip=BitVec.ofNat 16 (site+15)) := by
  obtain ⟨actual,reject,head,tail,cell,actualFound,rejectFound,base,bytes⟩ := fullCompile_nativeSourceCellRejectWindow compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have bytes3 : (image.code.drop (site-image.layout.codeStart)).take 3=[0x56,0x89,0xc6].map (BitVec.ofNat 8) := by
    have h := congrArg (fun bytes : List Byte => bytes.take 3) bytes
    simpa [List.take_take,wordBytes] using h
  have bytes7 : (image.code.drop (site-image.layout.codeStart)).take 7=[0x56,0x89,0xc6,0x8b,0x84,0,0].map (BitVec.ofNat 8) := by
    have h := congrArg (fun bytes : List Byte => bytes.take 7) bytes
    simpa [List.take_take,wordBytes] using h
  have bytes10 : (image.code.drop (site-image.layout.codeStart)).take 10=([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d]++wordBytes (pointerWord head)).map (BitVec.ofNat 8) := by
    have h := congrArg (fun bytes : List Byte => bytes.take 10) bytes
    simpa [List.take_take,wordBytes] using h
  have pushLoaded := nativeSourceCellPushLoaded_of_code base (by simpa [List.take_take] using congrArg (fun bytes : List Byte => bytes.take 1) bytes3) codeLoaded
  have pushCpu := nativeSourceCell_push_step_cpu pushLoaded cs entry
  have pushCode := nativeSourceCellAfterPush_code compiled codeLoaded ss upper
  have pushCs : (nativeSourceCellAfterPush st).segments .cs=BitVec.ofNat 16 image.executionSegment := cs
  have pushIP : (nativeSourceCellAfterPush st).ip=BitVec.ofNat 16 (site+1) := by
    change st.ip+1=BitVec.ofNat 16 (site+1);rw [entry];exact BitVec.ofNat_add_ofNat site 1
  have movCpu := nativeSourceCell_mov_step_cpu (nativeSourceCellMovLoaded_of_code base bytes3 pushCode) pushCs pushIP
  have movCode : CodeBytesLoaded image (nativeSourceHeader2 st) := by intro i byte h;exact pushCode i byte h
  have movCs : (nativeSourceHeader2 st).segments .cs=BitVec.ofNat 16 image.executionSegment := cs
  have movIP : (nativeSourceHeader2 st).ip=BitVec.ofNat 16 (site+3) := by
    change (nativeSourceCellAfterPush st).ip+2=BitVec.ofNat 16 (site+3);rw [pushIP];exact BitVec.ofNat_add_ofNat (site+1) 2
  have loadCpu := nativeSourceCell_load_step_cpu (nativeSourceCellLoadLoaded_of_code base bytes7 movCode) movCs movIP
  have loadCode : CodeBytesLoaded image (nativeSourceHeader3 st) := by intro i byte h;exact pushCode i byte h
  have loadCs : (nativeSourceHeader3 st).segments .cs=BitVec.ofNat 16 image.executionSegment := cs
  have loadIP : (nativeSourceHeader3 st).ip=BitVec.ofNat 16 (site+7) := by
    change (nativeSourceHeader2 st).ip+4=BitVec.ofNat 16 (site+7);rw [movIP];exact BitVec.ofNat_add_ofNat (site+3) 4
  have cmpCpu := nativeSourceCell_cmp_step_cpu (nativeSourceCellCmpLoaded_of_code base bytes10 loadCode) loadCs loadIP
  have cmpMemory : (nativeSourceHeader4 head st).memory=(nativeSourceCellAfterPush st).memory := by
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp,setFlags]
  have cmpSegments : (nativeSourceHeader4 head st).segments=st.segments := by
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellAfterPush,nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp,setFlags,storeWord,setMemory]
  have cmpCode : CodeBytesLoaded image (nativeSourceHeader4 head st) := by intro i byte h;rw [cmpMemory];exact pushCode i byte h
  have cmpIP : (nativeSourceHeader4 head st).ip=BitVec.ofNat 16 (site+10) := by
    change (nativeSourceHeader3 st).ip+3=BitVec.ofNat 16 (site+10);rw [loadIP];exact BitVec.ofNat_add_ofNat (site+7) 3
  have branchCpu := nativeSourceCell_rejectBranch_step_cpu (nativeSourceCellRejectBranchLoaded_of_code base bytes cmpCode) ((congrFun cmpSegments .cs).trans cs) cmpIP
  have branchMemory : (nativeSourceHeader5 head st).memory=(nativeSourceCellAfterPush st).memory := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z,cmpMemory]
  have finalCode : CodeBytesLoaded image (nativeSourceHeader5 head st) := by intro i byte h;rw [branchMemory];exact pushCode i byte h
  have length := congrArg List.length bytes
  simp only [List.length_take,List.length_drop,List.length_map,List.length_append] at length
  have size : (([0x56,0x89,0xc6,0x8b,0x84,0,0,0x3d]++wordBytes (pointerWord head)++[0x75,3,0xe9,3,0,0xe9]++relativeBytes reject (site+18))).length=18 := by simp [wordBytes,relativeBytes]
  have bound : site+18≤65536 := by
    have h := congrArg List.length bytes
    rw [List.length_take,List.length_drop,List.length_map,size] at h
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have branchRegs : (nativeSourceHeader5 head st).regs=(nativeSourceHeader4 head st).regs := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have frame : (nativeSourceHeader5 head st).regs .sp=st.regs .sp-2 ∧ (nativeSourceHeader5 head st).regs .si=st.regs .ax := by
    rw [branchRegs]
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellAfterPush,
      nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,nativeSourceCellPushInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp,setFlags,storeWord,setMemory]
  have saved : loadWord (nativeSourceHeader5 head st) .ss ((nativeSourceHeader5 head st).regs .sp)=st.regs .si := by
    have seg : (nativeSourceHeader5 head st).segments=st.segments := by
      cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z,cmpSegments]
    change read16 (nativeSourceHeader5 head st).memory (physical ((nativeSourceHeader5 head st).segments .ss) ((nativeSourceHeader5 head st).regs .sp))=st.regs .si
    rw [branchMemory,congrFun seg .ss,frame.1]
    exact stack_store_here (st:=st) (offset:=st.regs .sp-2) (st.regs .si)
  exact ⟨head,tail,reject,cell,rejectFound,.succ pushCpu (.succ movCpu (.succ loadCpu (.succ cmpCpu (.succ branchCpu (.zero _))))),finalCode,bound,frame.1,frame.2,saved,
    fun z => nativeSourceCell_rejectBranch_ip_of_zero cmpIP z,fun z => nativeSourceCell_rejectBranch_ip_of_not_zero cmpIP z⟩
end SlispCompiler.Correctness
