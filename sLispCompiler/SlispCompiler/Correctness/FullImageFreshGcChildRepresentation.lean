import SlispCompiler.Correctness.FullImageFreshGcPrefixFrame

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

/-- The procedure-specific semantic fact needed by the first recursive car
call.  The witness is structural (`Represents`), while its finite stack and
heap budgets are stated before executing the four-byte push/call prefix. -/
structure FullImageFreshGcChildPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve mark base next a : Nat)
    (environment candidate p q : Ptr) (childValue : Value) : Prop extends
    FullImageFreshGcPre image semantic machine limit reserve mark base next a
      environment candidate p q where
  childRepresents : Represents semantic.eval.data.heap p childValue
  childStackBudget :
    512 + 4 * (childValue.depth+1) + 4 ≤ (machine.regs .sp).toNat
  childHeapBudget : next + childValue.cells < 8192

/-- The actual three-instruction prefix and the structural child witness yield
both the full-image recursive entry and a well-founded depth measure. -/
theorem FullImageFreshGcChildPre.first_recursive_entry_measure
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr} {childValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcChildPre image semantic machine limit reserve mark
      base next a environment candidate p q childValue)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ArchitectureCore.Steps 3 machine child ∧
      FullImageGcRecursiveEntry image child semantic.eval.data.heap
        mark base next p 315 ∧
      FullImageGcRecursiveMeasure semantic.eval.data.heap p next
        (childValue.depth+1) (child.regs .sp).toNat := by
  dsimp only
  have reached := pre.toFullImageFreshGcPre.first_recursive_entry compiled ip
  have spNat : (machine.regs .sp-BitVec.ofNat 16 4).toNat =
      (machine.regs .sp).toNat-4 :=
    word_decrement_toNat (machine.regs .sp) 4 (by
      have := pre.toFullImageFreshGcPre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
      omega)
  have actual := pre.toFullImageFreshGcPre.steps_308_310_312 compiled ip
  have stackBudget : 512 + 4 * (childValue.depth+1) ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat := by
    rw [actual.2.2.2.2.2.2]
    change 512 + 4 * (childValue.depth+1) ≤
      (machine.regs .sp-BitVec.ofNat 16 4).toNat
    rw [spNat]
    exact (by have := pre.childStackBudget; omega)
  refine ⟨reached.1,reached.2,?_⟩
  exact fullImage_recursiveMeasure_of_represents pre.childRepresents
    stackBudget pre.childHeapBudget

/-- No successful machine history is assumed: `copy_complete` constructs the
successful abstract child run from the representation witness, staged
freshness, and depth fuel. -/
theorem FullImageFreshGcChildPre.first_recursive_copy_run
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr} {childValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcChildPre image semantic machine limit reserve mark
      base next a environment candidate p q childValue)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ r : CopyResult,
      ArchitectureCore.Steps 3 machine child ∧
      FullImageGcRecursiveEntry image child semantic.eval.data.heap
        mark base next p 315 ∧
      copy semantic.eval.data.heap mark (childValue.depth+1)
        semantic.eval.data.heap next p = some r ∧
      next ≤ r.next ∧ r.next < 8192 := by
  dsimp only
  have reached := pre.first_recursive_entry_measure compiled ip
  obtain ⟨r,run,lower,upper,_⟩ := copy_complete (mark := mark) pre.childRepresents
    (stagedHeap_freshFrom reached.2.1.staged)
    (by have := reached.2.1.staged.order
        have := reached.2.1.staged.lower
        omega)
    (show childValue.depth < childValue.depth+1 by omega)
  exact ⟨r,reached.1,reached.2.1,run,lower,by
    have := pre.childHeapBudget
    omega⟩

/-- This is the generalized first-layer interface replacing legacy
`GcEnvironment`/`RuntimeCodeLoaded`.  Its entry carries CS=the compiler's
execution segment and the patched/native executable views.  Proving this
interface is the remaining recursive-machine implementation obligation. -/
def FullImageGcMachineRefines (image : Image) : Prop :=
  ∀ {src h : Heap} {mark base fuel next : Nat} {p : Ptr} {r : CopyResult}
    {st : State} {returnIp : Nat},
    (∀ cell car cdr, src cell = some (car,cdr) →
      PtrInHeap base car ∧ PtrInHeap base cdr) →
    OldClosed src mark →
    copy src mark fuel h next p = some r →
    OldAgree src h base →
    FullImageGcRecursiveEntry image st h mark base next p returnIp →
    st.regs .bx = 2 → st.regs .si = encodeCell base →
    st.flags.direction = false →
    FullImageGcRecursiveStackBudget fuel st → r.next < 8192 →
    ∃ out steps,
      FullImageGcRecursivePost image st out r.heap mark base next r.next
        steps r.root

/-- The resource-preserving recursive implementation interface.  Unlike the
legacy `FullImageGcMachineRefines`, this contract makes preservation of the
compiled data image and the two concrete finish bounds part of the returned
machine post.  The facts are not inferred from a successful history: callers
must supply them at the recursive entry, and an implementation of this
interface must transport them through the actual recursive trace. -/
structure FullImageGcRecursiveOwnedPost (image : Image) (before out : State)
    (h : Heap) (mark base initialNext finalNext steps : Nat)
    (root : Ptr) : Prop where
  post : FullImageGcRecursivePost image before out h mark base initialNext
    finalNext steps root
  dataBytes : DataBytesLoaded image out
  entryStackFloor : 16416 ≤ (before.regs .sp).toNat
  heapRoom : finalNext + 1 < 8192

/-- The strengthened implementation obligation at one exact recursive fuel.
Keeping the fuel outside the quantified body is what lets a well-founded
induction supply the implementation for a strictly smaller child call without
assuming the global theorem being proved. -/
def FullImageGcMachineRefinesWithFinishAt (image : Image) (fuel : Nat) : Prop :=
  ∀ {src h : Heap} {mark base next : Nat} {p : Ptr} {r : CopyResult}
    {st : State} {returnIp : Nat},
    (∀ cell car cdr, src cell = some (car,cdr) →
      PtrInHeap base car ∧ PtrInHeap base cdr) →
    OldClosed src mark →
    copy src mark fuel h next p = some r →
    OldAgree src h base →
    FullImageGcRecursiveEntry image st h mark base next p returnIp →
    st.regs .bx = 2 → st.regs .si = encodeCell base →
    st.flags.direction = false →
    FullImageGcRecursiveStackBudget fuel st → r.next < 8192 →
    DataBytesLoaded image st → r.next + 1 < 8192 →
    image.initialHeap.size ≤ base →
    ∃ out steps,
      FullImageGcRecursiveOwnedPost image st out r.heap mark base next r.next
        steps r.root

/-- The public resource-preserving recursive implementation interface. -/
def FullImageGcMachineRefinesWithFinish (image : Image) : Prop :=
  ∀ fuel, FullImageGcMachineRefinesWithFinishAt image fuel

/-- The atom/retained-cell base branch of the full-image recursive machine.
It packages the common raw304→raw249→RET trace into the owned recursive post;
all preservation facts come from the concrete read-only frame, not from a
previously successful execution. -/
theorem FullImageGcRecursiveEntry.old_owned_post
    {text : String} {image : Image} {st : State} {h : Heap}
    {mark base next : Nat} {root : Ptr} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageGcRecursiveEntry image st h mark base next root returnIp)
    (dataBytes : DataBytesLoaded image st)
    (entryFloor : 16416 ≤ (st.regs .sp).toNat)
    (heapRoom : next + 1 < 8192)
    (old : OldPtr mark root) :
    ∃ target,
      lookupLabel image.labels 7 = .ok target ∧
      let atTarget := fullImageGcOldRouteAfter st target 249
      let out := consTail250After (consTail249After atTarget)
      FullImageGcRecursiveOwnedPost image st out h mark base next next 9 root := by
  have routePre := entry.toFullImageGcRaw304Pre compiled dataBytes entryFloor
  have baseBound : base < 8192 := by
    have := entry.staged.lower
    have := entry.staged.capacity
    omega
  have test : (encodePtr root).toNat < (encodeCell mark).toNat :=
    (gc_unsigned_test baseBound entry.staged.order entry.rootBound).2 old
  obtain ⟨target,found,totalSteps,rootWord,sp,returned,memory,segments,
      registers,direction⟩ := routePre.gc_old_target_owned_frame compiled test
  let atTarget := fullImageGcOldRouteAfter st target 249
  let out := consTail250After (consTail249After atTarget)
  have staged : StagedHeap out h mark base next :=
    stagedHeap_frame entry.staged (congrFun segments .ds) memory
      (registers .cx (by decide) (by decide) (by decide))
  have runtimeWrites : RuntimePatchesLoaded image out := by
    intro offset byte selected
    rw [memory]
    exact entry.runtimeWrites offset byte selected
  have nativeCode : CodeBytesLoaded image out := by
    intro i byte selected
    rw [memory]
    exact entry.nativeCode i byte selected
  have dataOut : DataBytesLoaded image out := by
    intro offset byte selected
    rw [memory]
    exact dataBytes offset byte selected
  have post : FullImageGcRecursivePost image st out h mark base next next 9 root :=
    ⟨totalSteps,Nat.le_refl _,staged,runtimeWrites,nativeCode,
      rootWord.trans (encodeGcPtr_old old).symm,sp,returned,
      (fun reg notAx notDi notSp notCx =>
        registers reg notAx notDi notSp),segments,direction,
      fun p outside => congrFun memory p⟩
  exact ⟨target,found,post,dataOut,entryFloor,heapRoom⟩

/-- A successful logical copy of an atom or retained cell is exactly the
unchanged heap/next/root result, so the common old route discharges that
entire stopping branch of the exact-fuel implementation. -/
theorem fullImageGc_stopped_owned_post
    {text : String} {image : Image} {src h : Heap}
    {mark base fuel next : Nat} {p : Ptr} {r : CopyResult}
    {st : State} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (copyRun : copy src mark fuel h next p = some r)
    (old : OldPtr mark p)
    (entry : FullImageGcRecursiveEntry image st h mark base next p returnIp)
    (dataBytes : DataBytesLoaded image st)
    (stackBudget : FullImageGcRecursiveStackBudget fuel st)
    (heapRoom : r.next + 1 < 8192) :
    ∃ out steps,
      FullImageGcRecursiveOwnedPost image st out r.heap mark base next r.next
        steps r.root := by
  cases fuel with
  | zero => simp [copy] at copyRun
  | succ fuel =>
    cases p with
    | atom symbol =>
      simp only [copy,Option.some.injEq] at copyRun
      cases copyRun
      obtain ⟨target,_,post⟩ := entry.old_owned_post compiled dataBytes
        stackBudget.entryFloor heapRoom trivial
      exact ⟨_,9,post⟩
    | cell a =>
      simp only [OldPtr] at old
      simp only [copy,if_pos old,Option.some.injEq] at copyRun
      cases copyRun
      obtain ⟨target,_,post⟩ := entry.old_owned_post compiled dataBytes
        stackBudget.entryFloor heapRoom old
      exact ⟨_,9,post⟩

/-- Decompose the fresh-cell case of the supplied logical run.  This theorem
does not construct a replacement run: its car/cdr runs and allocation witness
are definitionally the branches already present in `copyRun`. -/
theorem copy_succ_fresh_decompose
    {src h : Heap} {mark fuel next a : Nat} {car cdr : Ptr}
    {r : CopyResult}
    (notOld : ¬ a < mark)
    (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h next (.cell a) = some r) :
    ∃ rp rq,
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ := by
  cases carRun : copy src mark fuel h next car with
  | none => simp [copy,notOld,source,carRun] at copyRun
  | some rp =>
    cases cdrRun : copy src mark fuel rp.heap rp.next cdr with
    | none => simp [copy,notOld,source,carRun,cdrRun] at copyRun
    | some rq =>
      by_cases fresh : rq.heap rq.next = none ∧ mark ≤ rq.next
      · simp only [copy,if_neg notOld,source,carRun,cdrRun,if_pos fresh,
          Option.some.injEq] at copyRun
        cases copyRun
        exact ⟨rp,rq,rfl,cdrRun,fresh.1,fresh.2,rfl⟩
      · simp [copy,notOld,source,carRun,cdrRun,fresh] at copyRun

/-- The fresh branch of a supplied parent run reaches the actual recursive
car entry and exposes that run's predecessor-fuel car/cdr subruns.  The
machine prefix and the logical decomposition are proved independently and
then paired; no totality theorem is used to manufacture either subrun. -/
theorem fullImageGc_fresh_car_entry_from_run
    {text : String} {image : Image} {src h : Heap}
    {mark base fuel next a : Nat} {car cdr : Ptr} {r : CopyResult}
    {st : State} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (notOld : ¬ a < mark)
    (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h next (.cell a) = some r)
    (agree : OldAgree src h base)
    (entry : FullImageGcRecursiveEntry image st h mark base next (.cell a)
      returnIp)
    (dataBytes : DataBytesLoaded image st)
    (bx : st.regs .bx = 2)
    (si : st.regs .si = encodeCell base)
    (direction : st.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) st) :
    ∃ rp rq target landed child,
      lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Steps 8 st landed ∧
      landed.regs .sp = st.regs .sp ∧
      FullImageGcRecursiveFreshPre image landed h mark base next a car cdr ∧
      child = gcFresh312After (gcFresh310After (gcFresh308After landed)) ∧
      ArchitectureCore.Steps 3 landed child ∧
      FullImageGcRecursiveEntry image child h mark base next car 315 ∧
      DataBytesLoaded image child ∧
      child.regs .bx = 2 ∧ child.regs .si = encodeCell base ∧
      child.flags.direction = false ∧
      FullImageGcRecursiveStackBudget fuel child ∧
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      FullImageGcFreshPrefixFrame st child := by
  obtain ⟨rp,rq,carRun,cdrRun,fresh,nextFresh,result⟩ :=
    copy_succ_fresh_decompose notOld source copyRun
  have inSource : a < base := entry.rootBound
  have sourceH : h a = some (car,cdr) := (agree a inSource).trans source
  obtain ⟨target,found,route,freshPre⟩ := entry.toFresh308Pre compiled
    dataBytes stackBudget.entryFloor bx si direction sourceH (by omega)
  let landed := fullImageGcFreshRouteAfter st target 308
  have landedBudget : FullImageGcRecursiveStackBudget (fuel+1) landed := by
    unfold FullImageGcRecursiveStackBudget at stackBudget ⊢
    change 16416+4*(fuel+1) ≤
      ((fullImageGcFreshRouteAfter st target 308).regs .sp).toNat
    rw [(fullImageGcFreshRouteAfter_readonly st target 308).registers]
    exact stackBudget
  obtain ⟨childRoute,childEntry,childData,childBx,childSi,childDirection,
      childBudget⟩ := freshPre.childEntry compiled landedBudget
  let child := gcFresh312After (gcFresh310After (gcFresh308After landed))
  exact ⟨rp,rq,target,landed,child,found,route,
    congrFun (fullImageGcFreshRouteAfter_readonly st target 308).registers .sp,
    freshPre,rfl,childRoute,
    childEntry,childData,childBx,childSi,childDirection,childBudget,carRun,
    cdrRun,fresh,nextFresh,result,fullImageGcFreshPrefix_frame st target⟩

/-- Feed the exact car subrun extracted from the parent run to the
predecessor-fuel induction hypothesis.  Its heap bounds follow from the
supplied parent's strict finish bound and monotonicity of both subruns. -/
theorem fullImageGc_fresh_car_owned_from_run
    {text : String} {image : Image} {src h : Heap}
    {mark base fuel next a : Nat} {car cdr : Ptr} {r : CopyResult}
    {st : State} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (sourceChildren : ∀ cell p q, src cell = some (p,q) →
      PtrInHeap base p ∧ PtrInHeap base q)
    (closed : OldClosed src mark)
    (notOld : ¬ a < mark)
    (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h next (.cell a) = some r)
    (agree : OldAgree src h base)
    (entry : FullImageGcRecursiveEntry image st h mark base next (.cell a)
      returnIp)
    (dataBytes : DataBytesLoaded image st)
    (bx : st.regs .bx = 2)
    (si : st.regs .si = encodeCell base)
    (direction : st.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) st)
    (parentFinishRoom : r.next + 1 < 8192)
    (staticBound : image.initialHeap.size ≤ base)
    (ih : FullImageGcMachineRefinesWithFinishAt image fuel) :
    ∃ rp rq target landed child afterCar carSteps,
      lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Steps 8 st landed ∧
      landed.regs .sp = st.regs .sp ∧
      FullImageGcRecursiveFreshPre image landed h mark base next a car cdr ∧
      child = gcFresh312After (gcFresh310After (gcFresh308After landed)) ∧
      ArchitectureCore.Steps 3 landed child ∧
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      FullImageGcRecursiveOwnedPost image child afterCar rp.heap mark base next
        rp.next carSteps rp.root ∧
      FullImageGcFreshPrefixFrame st child := by
  obtain ⟨rp,rq,target,landed,child,found,route,landedSp,freshPre,childEq,childRoute,
      childEntry,childData,childBx,childSi,childDirection,childBudget,carRun,
      cdrRun,fresh,nextFresh,result,prefixFrame⟩ :=
    fullImageGc_fresh_car_entry_from_run compiled notOld source copyRun agree
      entry dataBytes bx si direction stackBudget
  have carLower := C.copy_next_mono carRun
  have cdrLower := C.copy_next_mono cdrRun
  rw [result] at parentFinishRoom
  change rq.next+1+1 < 8192 at parentFinishRoom
  have carCapacity : rp.next < 8192 := by omega
  have carFinishRoom : rp.next + 1 < 8192 := by omega
  obtain ⟨afterCar,carSteps,carOwned⟩ := ih sourceChildren closed carRun agree
    childEntry childBx childSi childDirection childBudget carCapacity childData
    carFinishRoom staticBound
  exact ⟨rp,rq,target,landed,child,afterCar,carSteps,found,route,landedSp,freshPre,
    childEq,childRoute,carRun,cdrRun,fresh,nextFresh,result,carOwned,prefixFrame⟩

/-- The one-cell reserve which the concrete post-recursive Cons allocation
needs in addition to the ordinary child heap budget.  Keeping this as a
separate input prevents the boundary case `r.next = 8191` from being hidden
inside the strengthened machine interface. -/
structure FullImageFreshGcChildFinishPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve mark base next a : Nat)
    (environment candidate p q : Ptr) (childValue : Value) : Prop extends
    FullImageFreshGcChildPre image semantic machine limit reserve mark base
      next a environment candidate p q childValue where
  childHeapFinishBudget : next + childValue.cells + 1 < 8192

/-- The resource-preserving recursive body.  The copy upper bound is derived
again from the representation witness, so the strict final one-cell room is a
consequence of `childHeapFinishBudget`, not an assumed successful machine
history. -/
theorem FullImageFreshGcChildFinishPre.first_recursive_owned_body_post
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr} {childValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcChildFinishPre image semantic machine limit reserve
      mark base next a environment candidate p q childValue)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (sourceChildren : ∀ cell car cdr,
      semantic.eval.data.heap cell = some (car,cdr) →
        PtrInHeap base car ∧ PtrInHeap base cdr)
    (closed : OldClosed semantic.eval.data.heap mark)
    (si : machine.regs .si = encodeCell base)
    (childData : DataBytesLoaded image
      (gcFresh312After (gcFresh310After (gcFresh308After machine))))
    (childRecursiveBudget : FullImageGcRecursiveStackBudget
      (childValue.depth+1)
      (gcFresh312After (gcFresh310After (gcFresh308After machine))))
    (staticBound : image.initialHeap.size ≤ base)
    (refines : FullImageGcMachineRefinesWithFinishAt image
      (childValue.depth+1)) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ r out steps,
      ArchitectureCore.Steps 3 machine child ∧
      copy semantic.eval.data.heap mark (childValue.depth+1)
        semantic.eval.data.heap next p = some r ∧
      FullImageGcRecursiveOwnedPost image child out r.heap mark base next
        r.next steps r.root := by
  dsimp only
  have reached := pre.toFullImageFreshGcChildPre.first_recursive_entry_measure
    compiled ip
  rcases reached.2.2 with ⟨_,_,_,stackBudget,_⟩
  obtain ⟨r,run,lower,upper,_⟩ := copy_complete (mark := mark)
    pre.toFullImageFreshGcChildPre.childRepresents
    (stagedHeap_freshFrom reached.2.1.staged)
    (by
      have := reached.2.1.staged.order
      have := reached.2.1.staged.lower
      omega)
    (by exact Nat.lt_add_one _)
  have capacity : r.next < 8192 := by
    have := pre.toFullImageFreshGcChildPre.childHeapBudget
    omega
  have finishRoom : r.next + 1 < 8192 := by
    have := pre.childHeapFinishBudget
    omega
  have bx :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .bx = 2 := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.toFullImageFreshGcChildPre.toFullImageFreshGcPre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.bx
  have childSi :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .si =
        encodeCell base := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using si
  have direction :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).flags.direction =
        false := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.toFullImageFreshGcChildPre.toFullImageFreshGcPre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.direction
  obtain ⟨out,steps,post⟩ := refines sourceChildren closed run
    (fun _ _ => rfl) reached.2.1 bx childSi direction childRecursiveBudget
    capacity childData finishRoom staticBound
  exact ⟨r,out,steps,reached.1,run,post⟩

/-- One recursive car body obtains a genuine semantic run and a full machine
post from the generalized implementation interface.  Termination comes only
from `Represents`; source closure/agreement and the SI convention remain
explicit inputs owned by the recursive-machine bridge. -/
theorem FullImageFreshGcChildPre.first_recursive_body_post
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr} {childValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcChildPre image semantic machine limit reserve mark
      base next a environment candidate p q childValue)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (sourceChildren : ∀ cell car cdr,
      semantic.eval.data.heap cell = some (car,cdr) →
        PtrInHeap base car ∧ PtrInHeap base cdr)
    (closed : OldClosed semantic.eval.data.heap mark)
    (si : machine.regs .si = encodeCell base)
    (childRecursiveBudget : FullImageGcRecursiveStackBudget
      (childValue.depth+1)
      (gcFresh312After (gcFresh310After (gcFresh308After machine))))
    (refines : FullImageGcMachineRefines image) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ r out steps,
      ArchitectureCore.Steps 3 machine child ∧
      copy semantic.eval.data.heap mark (childValue.depth+1)
        semantic.eval.data.heap next p = some r ∧
      FullImageGcRecursivePost image child out r.heap mark base next r.next
        steps r.root := by
  dsimp only
  obtain ⟨r,prefixSteps,entry,run,lower,capacity⟩ :=
    pre.first_recursive_copy_run compiled ip
  have bx :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .bx = 2 := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.toFullImageFreshGcPre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.bx
  have childSi :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .si =
        encodeCell base := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using si
  have direction :
      (gcFresh312After (gcFresh310After (gcFresh308After machine))).flags.direction =
        false := by
    simpa [gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
      using pre.toFullImageFreshGcPre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.direction
  have spNat : (machine.regs .sp-BitVec.ofNat 16 4).toNat =
      (machine.regs .sp).toNat-4 :=
    word_decrement_toNat (machine.regs .sp) 4 (by
      have := pre.toFullImageFreshGcPre.toFullImageGcDiPre.toFullImageGcGuardPre.stack_floor
      omega)
  have stackBudget : 512 + 4 * (childValue.depth+1) ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat := by
    rw [show ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp) =
      machine.regs .sp-4 from
        (pre.toFullImageFreshGcPre.steps_308_310_312 compiled ip).2.2.2.2.2.2]
    change 512 + 4 * (childValue.depth+1) ≤
      (machine.regs .sp-BitVec.ofNat 16 4).toNat
    rw [spNat]
    have := pre.childStackBudget
    omega
  obtain ⟨out,steps,post⟩ := refines sourceChildren closed run
    (fun _ _ => rfl) entry bx childSi direction childRecursiveBudget capacity
  exact ⟨r,out,steps,prefixSteps,run,post⟩

/-- The already-proved full-image wrapper/relocation and raw249 target give a
concrete first recursive body for an old child.  The conditional premise is
exactly the procedure contract transported to the child entry; termination is
not assumed, and the returned AX word is related to the semantic old pointer. -/
theorem FullImageFreshGcChildPre.first_recursive_old_post
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr} {childValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcChildPre image semantic machine limit reserve mark
      base next a environment candidate p q childValue)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (old : OldPtr mark p)
    (childPre : FullImageGcDiPre image semantic
      (gcFresh312After (gcFresh310After (gcFresh308After machine)))
      limit reserve environment p) :
    ∃ target,
      lookupLabel image.labels 7 = .ok target ∧
      let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
      let atTarget := fullImageGcOldRouteAfter child target 249
      let out := consTail250After (consTail249After atTarget)
      ArchitectureCore.Steps 9 child out ∧
      out.regs .ax = encodeGcPtr mark base p ∧
      out.regs .sp = atTarget.regs .sp+2 ∧
      out.ip = loadWord atTarget .ss (atTarget.regs .sp) ∧
      out.memory = atTarget.memory ∧ out.segments = atTarget.segments := by
  have reached := pre.toFullImageFreshGcPre.first_recursive_entry compiled ip
  have envEq : encodePtr environment = encodeCell mark :=
    pre.toFullImageFreshGcPre.environment_eq_mark
  have baseBound : base < 8192 := by
    have := reached.2.staged.lower
    have := reached.2.staged.capacity
    omega
  have test : (encodePtr p).toNat < (encodePtr environment).toNat := by
    rw [envEq]
    exact (gc_unsigned_test baseBound reached.2.staged.order
      reached.2.rootBound).2 old
  obtain ⟨target,found,routeSteps,bodySteps,totalSteps,rootWord,sp,returned,
      memory,segments⟩ := childPre.gc_old_target_body compiled reached.2.ip test
  refine ⟨target,found,totalSteps,?_,sp,returned,memory,segments⟩
  exact rootWord.trans (encodeGcPtr_old old).symm

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageFreshGcChildPre.first_recursive_entry_measure
#print axioms SlispCompiler.Correctness.FullImageFreshGcChildPre.first_recursive_copy_run
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.post
#print axioms SlispCompiler.Correctness.FullImageFreshGcChildFinishPre.first_recursive_owned_body_post
#print axioms SlispCompiler.Correctness.FullImageFreshGcChildPre.first_recursive_body_post
#print axioms SlispCompiler.Correctness.FullImageFreshGcChildPre.first_recursive_old_post
