import SectorLisp.X86.AdmittedGcOuterKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedGcCollectionBudgetDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/-- The same full448 collection post yields a genuine first return by its
actual admitted prefix and derived final SP crossing. No endpoint is assumed. -/
theorem gc_collection_lisp_admitted_first_return {Protected : Address → Prop}
    (world : BiosWorld) {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (ordered : HeapOrdered src)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap base p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512 + 4 * (v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 5 < 32768)
    (capacity : base + v.cells < 8192) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      copy src mark (v.depth+1) src base p = some r ∧
      Steps steps st out ∧
      C.HeapCollect mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      MachineHeap out (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      out.regs .ax = encodePtr (mapPtr (C.renumber mark base) r.root) ∧
      PtrInHeap (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      Represents (C.compactHeap r.heap mark base (r.next-base)) (mapPtr (C.renumber mark base) r.root) v ∧
      OldAgree src (C.compactHeap r.heap mark base (r.next-base)) mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address=st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      steps = 16+23*(r.next-base) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) steps st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
        steps st out world world [] ∧
      AdmittedBiosUntil Protected (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
        steps st out world world [] := by
  obtain ⟨r,out,steps,copied,cpu,logical,outHeap,outRoot,outBound,outValue,agree,
    returned,environment,outSp,outBytes,segments,direction,registers,cost,corePrefix,admittedPrefix⟩ :=
    gc_collection_lisp_admitted_stack_budget (Protected := Protected) world heap ordered value order
      loaded entry cs ss es bx forward root bound savedMark stack stackUpper capacity
  have six : (6 : Word).toNat=6 := by decide
  have crossed : (st.regs .sp).toNat+4<(out.regs .sp).toNat := by
    rw [outSp]
    simp only [BitVec.toNat_add,six]
    omega
  have stopped : AdmittedBiosUntil Protected
      (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
      0 out out world world [] := .done crossed
  have actual : AdmittedBiosUntil Protected
      (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
      steps st out world world [] := by
    simpa only [Nat.add_zero,List.nil_append] using admittedPrefix.append_until stopped
  exact ⟨r,out,steps,copied,cpu,logical,outHeap,outRoot,outBound,outValue,agree,
    returned,environment,outSp,outBytes,segments,direction,registers,cost,corePrefix,admittedPrefix,actual⟩

end SectorLisp.X86.FirmwareAdmittedGcCollectionBudgetDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCollectionBudgetDraft.gc_collection_lisp_admitted_first_return
