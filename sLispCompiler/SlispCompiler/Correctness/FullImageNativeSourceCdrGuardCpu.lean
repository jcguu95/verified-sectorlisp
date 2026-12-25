import SlispCompiler.Correctness.FullImageNativeSourceCdrGuardLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
def nativeSourceCdr1 (st : State) : State := RuntimeCore.execute false nativeSourceCdrLoadInstruction 4 st
def nativeSourceCdr2 (tail : Ptr) (st : State) : State := RuntimeCore.execute false (nativeSourceCellCmpInstruction tail) 3 (nativeSourceCdr1 st)
def nativeSourceCdr3 (tail : Ptr) (st : State) : State := RuntimeCore.execute false nativeSourceCellRejectBranchInstruction 2 (nativeSourceCdr2 tail st)
def nativeSourceCdr4 (tail : Ptr) (site reject : Nat) (st : State) : State :=
  setIp (nativeSourceCdr3 tail st) (BitVec.ofNat 16 (if (nativeSourceCdr2 tail st).flags.zero then site+33 else reject))
/-- The current CDR compare/branch/jump sequence is read-only except for AX and
arithmetic flags. These frames support the real saved-SI/caller resources. -/
theorem nativeSourceCdr4_frame (tail : Ptr) (site reject : Nat) (st : State) :
    (nativeSourceCdr4 tail site reject st).memory=st.memory ∧
    (nativeSourceCdr4 tail site reject st).segments=st.segments ∧
    (nativeSourceCdr4 tail site reject st).flags.direction=st.flags.direction ∧
    (∀ reg,reg≠.ax → (nativeSourceCdr4 tail site reject st).regs reg=st.regs reg) := by
  have memory : (nativeSourceCdr3 tail st).memory=(nativeSourceCdr2 tail st).memory := by
    cases z : (nativeSourceCdr2 tail st).flags.zero <;> simp [nativeSourceCdr3,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have segments : (nativeSourceCdr3 tail st).segments=(nativeSourceCdr2 tail st).segments := by
    cases z : (nativeSourceCdr2 tail st).flags.zero <;> simp [nativeSourceCdr3,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have flags : (nativeSourceCdr3 tail st).flags=(nativeSourceCdr2 tail st).flags := by
    cases z : (nativeSourceCdr2 tail st).flags.zero <;> simp [nativeSourceCdr3,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have regs : (nativeSourceCdr3 tail st).regs=(nativeSourceCdr2 tail st).regs := by
    cases z : (nativeSourceCdr2 tail st).flags.zero <;> simp [nativeSourceCdr3,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  refine ⟨?_,?_,?_,?_⟩
  · change (nativeSourceCdr3 tail st).memory=st.memory;rw [memory];rfl
  · change (nativeSourceCdr3 tail st).segments=st.segments;rw [segments];rfl
  · change (nativeSourceCdr3 tail st).flags.direction=st.flags.direction;rw [flags];rfl
  · intro reg distinct
    change (nativeSourceCdr3 tail st).regs reg=st.regs reg
    rw [regs]
    change (nativeSourceCdr1 st).regs reg=st.regs reg
    simp [nativeSourceCdr1,nativeSourceCdrLoadInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,distinct]
/-- The actual four CPU steps at+18 follow both second-guard outcomes. The
compiler supplies every byte and bound; no successful branch history assumed. -/
theorem fullCompile_native_source_cdr_guard4_cpu {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 (site+18)) :
    ∃ head tail reject,image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps 4 st (nativeSourceCdr4 tail site reject st) ∧ CodeBytesLoaded image (nativeSourceCdr4 tail site reject st) := by
  obtain ⟨head,tail,reject,cell,rejectFound,bound,cmpLoaded,branchLoaded⟩ := fullCompile_native_source_cdr_guard_loaded compiled nodeBound code found
  obtain ⟨lh,lt,lc,lb,loadLoaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound code found
  have loadCpu := nativeSourceCdr_load_cpu loadLoaded cs entry
  have loadIP : (nativeSourceCdr1 st).ip=BitVec.ofNat 16 (site+22) := by
    change st.ip+4=BitVec.ofNat 16 (site+22);rw [entry];exact BitVec.ofNat_add_ofNat (site+18) 4
  have cmpCpu : RuntimeCore.Step (nativeSourceCdr1 st) (nativeSourceCdr2 tail st) :=
    nativeSourceCell_cmp_step_cpu cmpLoaded cs (by simpa [Nat.add_assoc] using loadIP)
  have cmpIP : (nativeSourceCdr2 tail st).ip=BitVec.ofNat 16 (site+25) := by
    change (nativeSourceCdr1 st).ip+3=BitVec.ofNat 16 (site+25);rw [loadIP];exact BitVec.ofNat_add_ofNat (site+22) 3
  have branchCpu : RuntimeCore.Step (nativeSourceCdr2 tail st) (nativeSourceCdr3 tail st) :=
    nativeSourceCell_rejectBranch_step_cpu branchLoaded cs (by simpa [Nat.add_assoc] using cmpIP)
  have branchMemory : (nativeSourceCdr3 tail st).memory=st.memory := (nativeSourceCdr4_frame tail site reject st).1
  have branchSegments : (nativeSourceCdr3 tail st).segments=st.segments := (nativeSourceCdr4_frame tail site reject st).2.1
  have branchCode := branchLoaded.memory_frame branchMemory
  have jumpCpu : RuntimeCore.Step (nativeSourceCdr3 tail st) (nativeSourceCdr4 tail site reject st) := by
    cases z : (nativeSourceCdr2 tail st).flags.zero
    · have ip := nativeSourceCell_rejectBranch_ip_of_not_zero (target:=site+15) (by simpa [Nat.add_assoc] using cmpIP) z
      have step := fullImage_native_jump_target_cpu (nativeSourceHeader_reject_loaded branchCode)
        ((congrFun branchSegments .cs).trans cs) (by omega) ip
      simpa [nativeSourceCdr4,z] using step
    · have ip := nativeSourceCell_rejectBranch_ip_of_zero (target:=site+15) (by simpa [Nat.add_assoc] using cmpIP) z
      have step := fullImage_native_jump_target_cpu (nativeSourceHeader_skip_loaded branchCode)
        ((congrFun branchSegments .cs).trans cs) (by omega) ip
      simpa [nativeSourceCdr4,z,Nat.add_assoc] using step
  have finalCode : CodeBytesLoaded image (nativeSourceCdr4 tail site reject st) := by
    intro i byte member;rw [(nativeSourceCdr4_frame tail site reject st).1];exact code i byte member
  exact ⟨head,tail,reject,cell,rejectFound,.succ loadCpu (.succ cmpCpu (.succ branchCpu (.succ jumpCpu (.zero _)))),finalCode⟩
end SlispCompiler.Correctness
