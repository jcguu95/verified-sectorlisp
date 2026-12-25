import SlispCompiler.Correctness.FullImageFreshGcInductionTransport

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 262144
set_option maxHeartbeats 3000000

private theorem gcArchitectureSteps_append {m n : Nat} {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using .succ step (ih second)


private theorem architectureSteps_append_finish {m n : Nat}
    {start middle finish : State}
    (first : ArchitectureCore.Steps m start middle)
    (second : ArchitectureCore.Steps n middle finish) :
    ArchitectureCore.Steps (m+n) start finish := by
  induction first with
  | zero state => simpa using second
  | succ step remaining ih =>
    simpa [Nat.add_assoc,Nat.add_comm 1 n] using
      ArchitectureCore.Steps.succ step (ih second)

/-- The raw308 PUSH/MOV/CALL bodyPrefix consumes four bytes.  A parent reserve
larger by four therefore gives the child exactly its requested reserve. -/
theorem FullImageFreshGcPre.recursive_room {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a : Nat}
    {environment candidate p q : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308) :
    RuntimeStackRoom semantic
      (gcFresh312After (gcFresh310After (gcFresh308After machine)))
      limit childReserve := by
  have stack := (pre.steps_308_310_312 compiled ip).2.2.2.2.2.2
  exact runtime_stack_room_child
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre.room
    (offset := 4) (by omega) stack rfl

/-- The three semantic/full-image views not yet framed by r27's two real stack
stores.  This is narrower than the former whole child-route assumption: stack
room, register/segment identities, executable views, DI and staged heap are
all proved separately. -/
structure FullImageGcPrefixSemanticTransport (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (child : State)
    (limit : Nat) (root : Ptr) : Prop where
  representation : RuntimeSpareRep semantic child limit
  dataBytes : DataBytesLoaded image child
  patchedRuntime : PatchedRuntimeCodeLoaded image child
  candidateBound : PtrInHeap semantic.eval.data.next root

/-- The two concrete SS stores at raw308 and raw312 preserve every semantic
and loader byte view needed by the recursive child.  The proof uses the data
stack floor and the distinct executable segment; it never identifies CS with
SS and assumes no prior successful execution. -/
theorem FullImageFreshGcPre.prefixSemanticTransport
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit reserve
      mark base next a environment candidate p q) :
    FullImageGcPrefixSemanticTransport image semantic
      (gcFresh312After (gcFresh310After (gcFresh308After machine))) limit p := by
  have call := pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre
  have guard := pre.toFullImageGcDiPre.toFullImageGcGuardPre
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have ss : machine.segments .ss = (0x7c0 : Word) := by
    simpa [addresses.dataSegment] using call.stackSegment
  have sp2Nat : (machine.regs .sp-2).toNat = (machine.regs .sp).toNat-2 :=
    word_decrement_toNat (machine.regs .sp) 2 (by
      have := guard.stack_floor
      omega)
  have sp4Nat : (machine.regs .sp-4).toNat = (machine.regs .sp).toNat-4 :=
    word_decrement_toNat (machine.regs .sp) 4 (by
      have := guard.stack_floor
      omega)
  let pushBefore := setReg (setIp machine (machine.ip+2)) .sp
    (machine.regs .sp-2)
  have pushLayout : FullImageDataStackWordLayout pushBefore
      (machine.regs .sp-2) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [pushBefore,setReg,setIp,addresses.dataSegment] using call.dataSegment
    · simpa [pushBefore,setReg,setIp] using ss
    · rw [sp2Nat]
      have := guard.stack_floor
      omega
    · rw [sp2Nat]
      have := call.room.upper
      omega
  have repPushBefore : RuntimeSpareRep semantic pushBefore limit := by
    have evaluation : EvalMemoryRep semantic.eval pushBefore := by
      refine ⟨?_,?_,?_⟩
      · refine ⟨?_,call.representation.runtime.evaluation.heap.capacity,?_,
          call.representation.runtime.evaluation.heap.domain,
          call.representation.runtime.evaluation.heap.children,?_⟩
        · simpa [pushBefore,setReg,setIp] using
            call.representation.runtime.evaluation.heap.ds
        · simpa [pushBefore,setReg,setIp] using
            call.representation.runtime.evaluation.heap.frontier
        · intro address car cdr found
          simpa [MachineCell,loadWord,pushBefore,setReg,setIp] using
            call.representation.runtime.evaluation.heap.encoded
              address car cdr found
      · intro symbol car cdr found
        simpa [MachineCell,loadWord,pushBefore,setReg,setIp] using
          call.representation.runtime.evaluation.atomic symbol car cdr found
      · simpa [pushBefore,setReg,setIp] using
          call.representation.runtime.evaluation.cache
    apply runtime_spare_readonly_rep call.representation
      evaluation
    · simp [pushBefore,setReg,setIp]
    · simp [pushBefore,setReg,setIp]
  have repPushStore :=
    SlispCompiler.Correctness.RuntimeSpareRep.fullImage_stack_store
      repPushBefore pushLayout
    (value := readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by
      have floor := call.room.spare
      have reserveFloor := guard.guardReserve
      rw [sp2Nat]
      omega)
    (by
      intro symbol car cdr defined
      have floor := call.room.atomic symbol car cdr defined
      have reserveFloor := guard.guardReserve
      rw [sp2Nat]
      omega)
  have repPush : RuntimeSpareRep semantic (gcFresh308After machine) limit := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,pushBefore]
      using repPushStore
  have dataPushBefore : DataBytesLoaded image pushBefore := by
    simpa [DataBytesLoaded,pushBefore,setReg,setIp] using guard.dataBytes
  have dataPushStore :=
    dataPushBefore.fullImage_stack_store compiled (st := pushBefore) pushLayout
      (value := readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
      (by rw [sp2Nat]; have := guard.stack_floor; omega)
  have dataPush : DataBytesLoaded image (gcFresh308After machine) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,pushBefore]
      using dataPushStore
  have patchedPushStore := call.patchedRuntime.fullImage_stack_store compiled
    (st := pushBefore) (offset := machine.regs .sp-2)
    (value := readOperand machine (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by simpa [pushBefore,setReg,setIp] using ss) pushLayout.upper
  have patchedPush : PatchedRuntimeCodeLoaded image
      (gcFresh308After machine) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,pushBefore]
      using patchedPushStore
  have repMov : RuntimeSpareRep semantic
      (gcFresh310After (gcFresh308After machine)) limit := by
    have evaluation : EvalMemoryRep semantic.eval
        (gcFresh310After (gcFresh308After machine)) := by
      refine ⟨?_,?_,?_⟩
      · refine ⟨?_,repPush.runtime.evaluation.heap.capacity,?_,
          repPush.runtime.evaluation.heap.domain,
          repPush.runtime.evaluation.heap.children,?_⟩
        · simpa [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
            LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
            writeOperand,setReg,setIp] using repPush.runtime.evaluation.heap.ds
        · simpa [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
            LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
            writeOperand,setReg,setIp] using repPush.runtime.evaluation.heap.frontier
        · intro address car cdr found
          simpa [MachineCell,loadWord,gcFresh310After,gcFresh310Instruction,
            RuntimeCore.execute,LogicCore.execute,FullCore.execute,
            SectorLisp.X86.execute,writeOperand,setReg,setIp] using
              repPush.runtime.evaluation.heap.encoded address car cdr found
      · intro symbol car cdr found
        simpa [MachineCell,loadWord,gcFresh310After,gcFresh310Instruction,
          RuntimeCore.execute,LogicCore.execute,FullCore.execute,
          SectorLisp.X86.execute,writeOperand,setReg,setIp] using
            repPush.runtime.evaluation.atomic symbol car cdr found
      · simpa [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
          LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
          writeOperand,setReg,setIp] using repPush.runtime.evaluation.cache
    apply runtime_spare_readonly_rep repPush evaluation
    · simp [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
        setReg,setIp]
    · simp [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
        setReg,setIp]
  have dataMov : DataBytesLoaded image
      (gcFresh310After (gcFresh308After machine)) := by
    simpa [DataBytesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using dataPush
  have patchedMov : PatchedRuntimeCodeLoaded image
      (gcFresh310After (gcFresh308After machine)) := by
    rcases patchedPush with ⟨byte,members,bytes⟩
    refine ⟨byte,members,?_⟩
    intro i bound
    simpa [gcFresh310After,gcFresh310Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
      setReg,setIp] using bytes i bound
  have spMov : (gcFresh310After (gcFresh308After machine)).regs .sp =
      machine.regs .sp-2 := by
    simp [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory]
  have callOffset :
      (gcFresh310After (gcFresh308After machine)).regs .sp-2 =
        machine.regs .sp-4 := by
    rw [spMov]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    have := guard.stack_floor
    omega
  let callBefore := setReg
    (setIp (gcFresh310After (gcFresh308After machine))
      ((gcFresh310After (gcFresh308After machine)).ip+3)) .sp
    ((gcFresh310After (gcFresh308After machine)).regs .sp-2)
  have callLayout : FullImageDataStackWordLayout callBefore
      ((gcFresh310After (gcFresh308After machine)).regs .sp-2) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [callBefore,setReg,setIp,gcFresh310After,gcFresh310Instruction,
        gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
        storeWord,setMemory] using pre.staged.ds
    · simpa [callBefore,setReg,setIp,gcFresh310After,gcFresh310Instruction,
        gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
        storeWord,setMemory] using ss
    · rw [callOffset,sp4Nat]
      have := guard.stack_floor
      omega
    · rw [callOffset,sp4Nat]
      have := call.room.upper
      omega
  have repCallBefore : RuntimeSpareRep semantic callBefore limit := by
    have evaluation : EvalMemoryRep semantic.eval callBefore := by
      refine ⟨?_,?_,?_⟩
      · refine ⟨?_,repMov.runtime.evaluation.heap.capacity,?_,
          repMov.runtime.evaluation.heap.domain,
          repMov.runtime.evaluation.heap.children,?_⟩
        · simpa [callBefore,setReg,setIp] using
            repMov.runtime.evaluation.heap.ds
        · simpa [callBefore,setReg,setIp] using
            repMov.runtime.evaluation.heap.frontier
        · intro address car cdr found
          simpa [MachineCell,loadWord,callBefore,setReg,setIp] using
            repMov.runtime.evaluation.heap.encoded address car cdr found
      · intro symbol car cdr found
        simpa [MachineCell,loadWord,callBefore,setReg,setIp] using
          repMov.runtime.evaluation.atomic symbol car cdr found
      · simpa [callBefore,setReg,setIp] using repMov.runtime.evaluation.cache
    apply runtime_spare_readonly_rep repMov evaluation
    · simp [callBefore,setReg,setIp]
    · simp [callBefore,setReg,setIp]
  have repCallStore :=
    SlispCompiler.Correctness.RuntimeSpareRep.fullImage_stack_store
      repCallBefore callLayout
    (value := (gcFresh310After (gcFresh308After machine)).ip+3)
    (by
      rw [callOffset,sp4Nat]
      have floor := call.room.spare
      have reserveFloor := guard.guardReserve
      omega)
    (by
      intro symbol car cdr defined
      have floor := call.room.atomic symbol car cdr defined
      have reserveFloor := guard.guardReserve
      rw [callOffset,sp4Nat]
      omega)
  have dataCallBefore : DataBytesLoaded image callBefore := by
    simpa [DataBytesLoaded,callBefore,setReg,setIp] using dataMov
  have dataCallStore := dataCallBefore.fullImage_stack_store compiled
    (st := callBefore) callLayout
    (value := (gcFresh310After (gcFresh308After machine)).ip+3)
    (by rw [callOffset,sp4Nat]; have := guard.stack_floor; omega)
  have patchedCallStore := patchedMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After machine)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After machine)).ip+3)
    callLayout.ss callLayout.upper
  refine ⟨?_,?_,?_,?_⟩
  · have evaluation : EvalMemoryRep semantic.eval
        (gcFresh312After (gcFresh310After (gcFresh308After machine))) := by
      refine ⟨?_,?_,?_⟩
      · refine ⟨?_,repCallStore.runtime.evaluation.heap.capacity,?_,
          repCallStore.runtime.evaluation.heap.domain,
          repCallStore.runtime.evaluation.heap.children,?_⟩
        · simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
            LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
            callBefore,setReg,setIp] using
              repCallStore.runtime.evaluation.heap.ds
        · simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
            LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
            callBefore,setReg,setIp] using
              repCallStore.runtime.evaluation.heap.frontier
        · intro address car cdr found
          simpa [MachineCell,loadWord,gcFresh312After,gcFresh312Instruction,
            RuntimeCore.execute,LogicCore.execute,FullCore.execute,
            SectorLisp.X86.execute,callBefore,setReg,setIp] using
              repCallStore.runtime.evaluation.heap.encoded
                address car cdr found
      · intro symbol car cdr found
        simpa [MachineCell,loadWord,gcFresh312After,gcFresh312Instruction,
          RuntimeCore.execute,LogicCore.execute,FullCore.execute,
          SectorLisp.X86.execute,callBefore,setReg,setIp] using
            repCallStore.runtime.evaluation.atomic symbol car cdr found
      · simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
          LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
          callBefore,setReg,setIp] using repCallStore.runtime.evaluation.cache
    apply runtime_spare_readonly_rep repCallStore evaluation
    · simp [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,callBefore,
        setReg,setIp]
    · simp [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,callBefore,
        setReg,setIp]
  · simpa [DataBytesLoaded,gcFresh312After,gcFresh312Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,callBefore,setReg,setIp] using dataCallStore
  · rcases patchedCallStore with ⟨byte,members,bytes⟩
    refine ⟨byte,members,?_⟩
    intro i bound
    simpa [gcFresh312After,gcFresh312Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,callBefore,
      setReg,setIp] using bytes i bound
  · exact call.representation.runtime.evaluation.heap.children a p q pre.source |>.1

/-- All remaining fields of the recursive procedure precondition are
transported by the actual bodyPrefix.  The semantic byte views are constructed
from the same parent precondition rather than supplied by an external owner. -/
theorem FullImageFreshGcPre.childDiPre {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a : Nat}
    {environment candidate p q : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15904 ≤ childReserve) :
    FullImageGcDiPre image semantic
      (gcFresh312After (gcFresh310After (gcFresh308After machine)))
      limit childReserve environment p := by
  let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
  have semanticTransport := pre.prefixSemanticTransport compiled
  have reached := pre.steps_308_310_312 compiled ip
  have room := pre.recursive_room compiled ip
  have frameSegments : child.segments = machine.segments := by
    simp [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
  have frameBx : child.regs .bx = machine.regs .bx := by
    simp [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
  have frameDx : child.regs .dx = machine.regs .dx := by
    simp [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
  have frameDirection : child.flags.direction = machine.flags.direction := by
    simp [child,gcFresh312After,gcFresh312Instruction,gcFresh310After,
      gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]
  have parentCall :=
    pre.toFullImageGcDiPre.toFullImageGcGuardPre.toFullImageCallPre
  have call : FullImageCallPre image semantic child limit childReserve environment :=
    ⟨semanticTransport.representation,room,reached.2.2.2.1,reached.2.2.1,
      semanticTransport.patchedRuntime,
      (congrFun frameSegments .cs).trans parentCall.codeSegment,
      (congrFun frameSegments .ds).trans parentCall.dataSegment,
      (congrFun frameSegments .ss).trans parentCall.stackSegment,
      (congrFun frameSegments .es).trans parentCall.extraSegment,
      frameBx.trans parentCall.bx,frameDirection.trans parentCall.direction,
      frameDx.trans parentCall.environmentWord,parentCall.environmentBound⟩
  have guard : FullImageGcGuardPre image semantic child limit childReserve environment :=
    ⟨call,semanticTransport.dataBytes,childGuardReserve⟩
  exact ⟨guard,reached.2.2.2.2.1,semanticTransport.candidateBound⟩

/-- The patched wrapper/guard/DI route contains no memory write and preserves
DS and CX; consequently every staged heap survives landing at raw308. -/
theorem fullImageGcFreshRoute_stagedHeap {st : State} {h : Heap}
    {mark base next target freshTarget : Nat}
    (heap : StagedHeap st h mark base next) :
    StagedHeap (fullImageGcFreshRouteAfter st target freshTarget)
      h mark base next := by
  let s1 := fullImageGcPatchAfter st target
  let s2 := fullImageGcGuardAfterCmp st target
  let s3 := fullImageGcGuardAfterBranch st target
  let s4 := fullImageGcGuardAfterSkip st target
  let s5 := fullImageGcDiAfterCmp st target
  let s6 := fullImageGcDiAfterBranch st target
  let s7 := fullImageGcFreshSkipAfter st target
  have h1 : StagedHeap s1 h mark base next := stagedHeap_frame heap rfl rfl rfl
  have h2 : StagedHeap s2 h mark base next := stagedHeap_frame h1
    (congrFun (nativeCons_cmp_segments s1) .ds)
    (nativeCons_cmp_memory s1) (congrFun (nativeCons_cmp_registers s1) .cx)
  have h3 : StagedHeap s3 h mark base next := stagedHeap_frame h2
    (congrFun (nativeCons_guardBranch_segments s2) .ds)
    (nativeCons_guardBranch_memory s2)
    (congrFun (nativeCons_guardBranch_registers s2) .cx)
  have h4 : StagedHeap s4 h mark base next := stagedHeap_frame h3
    (congrFun (nativeCons_guardSkip_segments s3) .ds)
    (nativeCons_guardSkip_memory s3)
    (congrFun (nativeCons_guardSkip_registers s3) .cx)
  have h5 : StagedHeap s5 h mark base next := stagedHeap_frame h4 rfl rfl rfl
  have h6 : StagedHeap s6 h mark base next := stagedHeap_frame h5
    (congrFun (nativeCons_guardBranch_segments s5) .ds)
    (nativeCons_guardBranch_memory s5)
    (congrFun (nativeCons_guardBranch_registers s5) .cx)
  have h7 : StagedHeap s7 h mark base next := stagedHeap_frame h6 rfl rfl rfl
  exact stagedHeap_frame h7 rfl rfl rfl

theorem fullImageGcFreshRoute_sp (st : State) (target freshTarget : Nat) :
    (fullImageGcFreshRouteAfter st target freshTarget).regs .sp =
      st.regs .sp := by
  let s1 := fullImageGcPatchAfter st target
  let s2 := fullImageGcGuardAfterCmp st target
  let s3 := fullImageGcGuardAfterBranch st target
  let s4 := fullImageGcGuardAfterSkip st target
  let s5 := fullImageGcDiAfterCmp st target
  let s6 := fullImageGcDiAfterBranch st target
  let s7 := fullImageGcFreshSkipAfter st target
  calc
    (fullImageGcFreshRouteAfter st target freshTarget).regs .sp = s7.regs .sp := rfl
    _ = s6.regs .sp := rfl
    _ = s5.regs .sp := congrFun (nativeCons_guardBranch_registers s5) .sp
    _ = s4.regs .sp := rfl
    _ = s3.regs .sp := congrFun (nativeCons_guardSkip_registers s3) .sp
    _ = s2.regs .sp := congrFun (nativeCons_guardBranch_registers s2) .sp
    _ = s1.regs .sp := congrFun (nativeCons_cmp_registers s1) .sp
    _ = st.regs .sp := rfl

/-- The fixed relocation route is control-only for SI.  This is the concrete
register frame used to transport the induction base convention to raw308. -/
theorem fullImageGcFreshRoute_si (st : State) (target freshTarget : Nat) :
    (fullImageGcFreshRouteAfter st target freshTarget).regs .si =
      st.regs .si := by
  let s1 := fullImageGcPatchAfter st target
  let s2 := fullImageGcGuardAfterCmp st target
  let s3 := fullImageGcGuardAfterBranch st target
  let s4 := fullImageGcGuardAfterSkip st target
  let s5 := fullImageGcDiAfterCmp st target
  let s6 := fullImageGcDiAfterBranch st target
  let s7 := fullImageGcFreshSkipAfter st target
  calc
    (fullImageGcFreshRouteAfter st target freshTarget).regs .si =
        s7.regs .si := rfl
    _ = s6.regs .si := rfl
    _ = s5.regs .si := congrFun (nativeCons_guardBranch_registers s5) .si
    _ = s4.regs .si := rfl
    _ = s3.regs .si := congrFun (nativeCons_guardSkip_registers s3) .si
    _ = s2.regs .si := congrFun (nativeCons_guardBranch_registers s2) .si
    _ = s1.regs .si := congrFun (nativeCons_cmp_registers s1) .si
    _ = st.regs .si := rfl

/-- PUSH/MOV/CALL at raw308 changes DI and SP, but preserves SI. -/
theorem gcFreshPrefix_si (st : State) :
    (gcFresh312After (gcFresh310After (gcFresh308After st))).regs .si =
      st.regs .si := by
  simp [gcFresh312After,gcFresh312Instruction,gcFresh310After,
    gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,writeOperand,setReg,setIp,storeWord,setMemory]

/-- The genuinely semantic inputs not implied by `StagedHeap`: the source
heap's entire domain lies below the scratch base, that source heap is ordered,
and the parent carries the base in SI.  Keeping these facts at the parent
state avoids a higher-order postulated invariant for every possible landing
state. -/
structure FullImageGcInductionOwner
    (semantic : AssemblyConcrete.RuntimeEvalState) (parent : State)
    (base : Nat) : Prop where
  sourceBound : ∀ cell car cdr,
    semantic.eval.data.heap cell = some (car,cdr) → cell < base
  ordered : HeapOrdered semantic.eval.data.heap
  si : parent.regs .si = encodeCell base

/-- The source-cell side conditions decide the DI comparison independently of
the route and child-transport packaging. -/
theorem FullImageFreshGcPre.freshCandidate_of_cell {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit reserve
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b) :
    ¬ (encodePtr p).toNat < (encodePtr environment).toNat := by
  have reached := pre.first_recursive_entry compiled ip
  have envEq := pre.environment_eq_mark
  have baseBound : base < 8192 := by
    have := reached.2.staged.lower
    have := reached.2.staged.capacity
    omega
  intro less
  rw [envEq] at less
  have old := (gc_unsigned_test baseBound reached.2.staged.order
    reached.2.rootBound).1 less
  rw [candidateCell] at old
  change b < mark at old
  omega

/-- Named landing facts keep the large route state out of the final dependent
existential constructor. -/
structure FullImageFreshGcLanded (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (child : State)
    (limit reserve mark base next : Nat) (environment p : Ptr)
    (carValue : Value) (state : State) : Prop where
  route : ArchitectureCore.Steps 8 child state
  ip : state.ip = BitVec.ofNat 16 308
  procedure : FullImageGcDiPre image semantic state limit reserve environment p
  staged : StagedHeap state semantic.eval.data.heap mark base next
  markWord : state.regs .dx = encodeCell mark
  stackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤ (state.regs .sp).toNat
  sp : state.regs .sp = child.regs .sp

/-- The relocation witness is separated from the staged/resource frame so
elaboration never normalizes both layers in one proof term. -/
structure FullImageFreshGcRelocation308 (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (child : State)
    (limit reserve : Nat) (environment p : Ptr) (target : Nat) : Prop where
  route : ArchitectureCore.Steps 8 child
    (fullImageGcFreshRouteAfter child target 308)
  ip : (fullImageGcFreshRouteAfter child target 308).ip = BitVec.ofNat 16 308
  procedure : FullImageGcDiPre image semantic
    (fullImageGcFreshRouteAfter child target 308) limit reserve environment p

/-- The fresh comparison and assembler label identity produce only the
raw308 relocation witness. -/
theorem FullImageFreshGcPre.freshRelocation308 {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15904 ≤ childReserve)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ target, FullImageFreshGcRelocation308 image semantic child limit
      childReserve environment p target := by
  dsimp only
  have childPre := pre.childDiPre compiled ip childGuardReserve
  have reached := pre.first_recursive_entry compiled ip
  have fresh := pre.freshCandidate_of_cell compiled ip candidateCell source
    inSource newCell
  obtain ⟨target,freshTarget,found,freshFound,route,landedIp,routePre⟩ :=
    childPre.gc_fresh_relocation compiled reached.2.ip fresh
  have raw := fullCompile_rawGcLabels compiled
  have freshEq : freshTarget = 308 := by
    rw [raw.2] at freshFound
    exact (Except.ok.inj freshFound).symm
  subst freshTarget
  exact ⟨target,route,landedIp,routePre⟩

/-- The fixed fresh route is control-only for the staged heap. -/
theorem FullImageFreshGcPre.relocation_staged {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine child : State}
    {limit reserve mark base next a : Nat}
    {environment candidate p q : Ptr} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit reserve
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childEq : child = gcFresh312After (gcFresh310After (gcFresh308After machine))) :
    StagedHeap (fullImageGcFreshRouteAfter child target 308)
      semantic.eval.data.heap mark base next := by
  subst child
  have reached := pre.first_recursive_entry compiled ip
  exact fullImageGcFreshRoute_stagedHeap
    (target := target) (freshTarget := 308) reached.2.staged

/-- The relocated procedure retains DX, which is the staged-heap mark. -/
theorem FullImageFreshGcPre.relocation_markWord
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine child : State} {limit parentReserve routeReserve mark base next a : Nat}
    {environment candidate p q : Ptr} {target : Nat}
    (pre : FullImageFreshGcPre image semantic machine limit parentReserve
      mark base next a environment candidate p q)
    (relocation : FullImageFreshGcRelocation308 image semantic child limit
      routeReserve environment p target) :
    (fullImageGcFreshRouteAfter child target 308).regs .dx = encodeCell mark :=
  relocation.procedure.toFullImageGcGuardPre.toFullImageCallPre.environmentWord.trans
    pre.environment_eq_mark

/-- The fixed fresh route preserves SP and hence every child stack budget. -/
theorem relocation_stackBudget {child : State} {target : Nat} {carValue : Value}
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      (child.regs .sp).toNat) :
    512 + 4 * (carValue.depth+1) + 4 ≤
      ((fullImageGcFreshRouteAfter child target 308).regs .sp).toNat := by
  rw [fullImageGcFreshRoute_sp]
  exact carStackBudget

/-- A fixed raw308 relocation preserves the staged heap and stack budget and
supplies the mark word. -/
theorem FullImageFreshGcPre.landFreshChildAt {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine child : State}
    {limit childReserve mark base next a : Nat}
    {environment candidate p q : Ptr} {carValue : Value} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childEq : child = gcFresh312After (gcFresh310After (gcFresh308After machine)))
    (relocation : FullImageFreshGcRelocation308 image semantic child limit
      childReserve environment p target)
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      (child.regs .sp).toNat) :
    FullImageFreshGcLanded image semantic child limit childReserve mark base next
      environment p carValue (fullImageGcFreshRouteAfter child target 308) := by
  exact ⟨relocation.route,relocation.ip,relocation.procedure,
    pre.relocation_staged compiled ip childEq,
    pre.relocation_markWord relocation,
    relocation_stackBudget carStackBudget,fullImageGcFreshRoute_sp child target 308⟩

/-- The two independently elaborated layers produce all machine-side facts
needed by the recursive child. -/
theorem FullImageFreshGcPre.landFreshChild {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr} {carValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15904 ≤ childReserve)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b)
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ state, FullImageFreshGcLanded image semantic child limit childReserve
      mark base next environment p carValue state := by
  dsimp only
  let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
  obtain ⟨target,relocation⟩ := pre.freshRelocation308 compiled ip
    childGuardReserve candidateCell source inSource newCell
  exact ⟨fullImageGcFreshRouteAfter child target 308,
    pre.landFreshChildAt compiled ip rfl relocation carStackBudget⟩

/-- Pure packaging of named landing facts with the semantic child fields. -/
theorem FullImageFreshGcLanded.existsChildTransport
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {child state : State} {limit reserve mark base next b : Nat}
    {environment p car cdr : Ptr} {carValue : Value}
    (landed : FullImageFreshGcLanded image semantic child limit reserve
      mark base next environment p carValue state)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b)
    (carRepresents : Represents semantic.eval.data.heap car carValue)
    (carHeapBudget : next + carValue.cells < 8192) :
    FullImageFreshGcChildTransport image semantic child state limit reserve
      mark base next b environment p car cdr carValue :=
  ⟨landed.route,landed.ip,landed.procedure,landed.staged,
    landed.markWord,candidateCell,source,inSource,newCell,carRepresents,
    landed.stackBudget,carHeapBudget,landed.sp⟩

/-- From the narrowed bodyPrefix semantic contract, the parent precondition now
constructs the complete r30 fresh-child transport.  Only semantic child-tree
facts and their finite budgets are supplied by the induction invariant. -/
theorem FullImageFreshGcPre.buildChildTransport {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr} {carValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15904 ≤ childReserve)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b)
    (carRepresents : Represents semantic.eval.data.heap car carValue)
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat)
    (carHeapBudget : next + carValue.cells < 8192) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ landed,
      FullImageFreshGcChildTransport image semantic child landed limit
        childReserve mark base next b environment p car cdr carValue := by
  dsimp only
  let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
  obtain ⟨state,landed⟩ := pre.landFreshChild compiled ip childGuardReserve
    candidateCell source inSource newCell carStackBudget
  exact ⟨state,landed.existsChildTransport candidateCell source inSource
    newCell carRepresents carHeapBudget⟩

/-- The actual bodyPrefix and relocation construct both the child transport and
its landing invariant.  Only the two parent-state facts that are not implied
by `StagedHeap` remain explicit; there is no assumed successful history and no
higher-order invariant for an arbitrary landing state. -/
theorem FullImageFreshGcPre.buildChildTransportWithInvariant
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr} {carValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15904 ≤ childReserve)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b)
    (carRepresents : Represents semantic.eval.data.heap car carValue)
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat)
    (carHeapBudget : next + carValue.cells < 8192)
    (owner : FullImageGcInductionOwner semantic machine base) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ landed,
      FullImageFreshGcChildTransport image semantic child landed limit
          childReserve mark base next b environment p car cdr carValue ∧
        FullImageGcInductionInvariants semantic landed mark base := by
  dsimp only
  let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
  obtain ⟨target,relocation⟩ := pre.freshRelocation308 compiled ip
    childGuardReserve candidateCell source inSource newCell
  let landed := fullImageGcFreshRouteAfter child target 308
  have landedFacts : FullImageFreshGcLanded image semantic child limit
      childReserve mark base next environment p carValue landed :=
    pre.landFreshChildAt compiled ip rfl relocation carStackBudget
  have transport := landedFacts.existsChildTransport candidateCell source
    inSource newCell carRepresents carHeapBudget
  have landedSi : landed.regs .si = encodeCell base := by
    calc
      landed.regs .si = child.regs .si :=
        fullImageGcFreshRoute_si child target 308
      _ = machine.regs .si := gcFreshPrefix_si machine
      _ = encodeCell base := owner.si
  exact ⟨landed,transport,⟨owner.sourceBound,owner.ordered,
    landedSi⟩⟩

/-- The actual child transport feeds the existing well-founded car layer.
The semantic bodyPrefix transport and landing invariant are constructed from the
actual bodyPrefix/relocation frames and the minimal parent induction owner.  No
successful child history is assumed. -/
theorem FullImageFreshGcPre.firstFreshCarRecursiveLayer
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr} {carValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15904 ≤ childReserve)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b)
    (carRepresents : Represents semantic.eval.data.heap car carValue)
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat)
    (carRecursiveStackBudget : FullImageGcRecursiveStackBudget
      ((carValue.depth+1)+1)
      (gcFresh312After (gcFresh310After (gcFresh308After machine))))
    (carHeapBudget : next + carValue.cells < 8192)
    (owner : FullImageGcInductionOwner semantic machine base)
    (refines : FullImageGcMachineRefines image) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ landed r out steps,
      FullImageFreshGcChildTransport image semantic child landed limit
        childReserve mark base next b environment p car cdr carValue ∧
      ArchitectureCore.Steps 8 child landed ∧
      ArchitectureCore.Steps 3 landed
        (gcFresh312After (gcFresh310After (gcFresh308After landed))) ∧
      FullImageGcRecursiveMeasure semantic.eval.data.heap car next
        (carValue.depth+1)
        ((gcFresh312After (gcFresh310After
          (gcFresh308After landed))).regs .sp).toNat ∧
      copy semantic.eval.data.heap mark (carValue.depth+1)
        semantic.eval.data.heap next car = some r ∧
      FullImageGcRecursivePost image
        (gcFresh312After (gcFresh310After (gcFresh308After landed))) out
        r.heap mark base next r.next steps r.root := by
  dsimp only
  obtain ⟨landed,transport,invariant⟩ :=
    pre.buildChildTransportWithInvariant compiled ip
    childGuardReserve candidateCell source inSource newCell
      carRepresents carStackBudget carHeapBudget owner
  have measured := transport.toChildPre.first_recursive_entry_measure
    compiled transport.landedIp
  have landedRecursiveBudget : FullImageGcRecursiveStackBudget
      ((carValue.depth+1)+1) landed := by
    unfold FullImageGcRecursiveStackBudget at carRecursiveStackBudget ⊢
    rw [transport.sp]
    exact carRecursiveStackBudget
  have grandchildSp := (transport.toChildPre.toFullImageFreshGcPre.steps_308_310_312
    compiled transport.landedIp).2.2.2.2.2.2
  have childRecursiveBudget := landedRecursiveBudget.afterFour grandchildSp
  obtain ⟨r,out,steps,route,prefixSteps,run,post⟩ :=
    fullImage_first_fresh_recursive_layer compiled transport
      invariant childRecursiveBudget refines
  exact ⟨landed,r,out,steps,transport,route,prefixSteps,measured.2.2,run,post⟩

/-- One resource-owned fresh recursive layer.  The extra heap premise is
strictly stronger than the legacy child budget by exactly the cell needed by
the concrete post-recursive Cons allocation.  Data bytes and the child stack
floor are derived from the actual raw308 bodyPrefix rather than repeated as
caller assumptions. -/
theorem FullImageFreshGcPre.firstFreshCarRecursiveOwnedLayer
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit childReserve mark base next a b : Nat}
    {environment candidate p q car cdr : Ptr} {carValue : Value}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageFreshGcPre image semantic machine limit (childReserve+4)
      mark base next a environment candidate p q)
    (ip : machine.ip = BitVec.ofNat 16 308)
    (childGuardReserve : 15908 ≤ childReserve)
    (candidateCell : p = .cell b)
    (source : semantic.eval.data.heap b = some (car,cdr))
    (inSource : b < base) (newCell : mark ≤ b)
    (carRepresents : Represents semantic.eval.data.heap car carValue)
    (carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤
      ((gcFresh312After (gcFresh310After (gcFresh308After machine))).regs .sp).toNat)
    (carRecursiveStackBudget :
      16416 + 4 * (carValue.depth+1) + 4 ≤
        ((gcFresh312After (gcFresh310After
          (gcFresh308After machine))).regs .sp).toNat)
    (carHeapFinishBudget : next + carValue.cells + 1 < 8192)
    (owner : FullImageGcInductionOwner semantic machine base)
    (staticBound : image.initialHeap.size ≤ base)
    (refines : FullImageGcMachineRefinesWithFinishAt image
      (carValue.depth+1)) :
    let child := gcFresh312After (gcFresh310After (gcFresh308After machine))
    ∃ landed r out steps,
      FullImageFreshGcChildTransport image semantic child landed limit
        childReserve mark base next b environment p car cdr carValue ∧
      ArchitectureCore.Steps 8 child landed ∧
      ArchitectureCore.Steps 3 landed
        (gcFresh312After (gcFresh310After (gcFresh308After landed))) ∧
      copy semantic.eval.data.heap mark (carValue.depth+1)
        semantic.eval.data.heap next car = some r ∧
      FullImageGcRecursiveOwnedPost image
        (gcFresh312After (gcFresh310After (gcFresh308After landed))) out
        r.heap mark base next r.next steps r.root := by
  dsimp only
  have carHeapBudget : next + carValue.cells < 8192 := by omega
  obtain ⟨landed,transport,invariant⟩ :=
    pre.buildChildTransportWithInvariant compiled ip (by omega)
      candidateCell source inSource newCell carRepresents carStackBudget
      carHeapBudget owner
  let finishPre : FullImageFreshGcChildFinishPre image semantic landed limit
      childReserve mark base next b environment p car cdr carValue :=
    ⟨transport.toChildPre,carHeapFinishBudget⟩
  let grandchild := gcFresh312After (gcFresh310After (gcFresh308After landed))
  have semanticTransport :=
    transport.toChildPre.toFullImageFreshGcPre.prefixSemanticTransport compiled
  have childData : DataBytesLoaded image grandchild := semanticTransport.dataBytes
  have landedLower :=
    transport.procedure.toFullImageGcGuardPre.toFullImageCallPre.room.lower
  have grandchildSp : grandchild.regs .sp = landed.regs .sp-4 := by
    exact (transport.toChildPre.toFullImageFreshGcPre.steps_308_310_312
      compiled transport.landedIp).2.2.2.2.2.2
  have landedSp : landed.regs .sp =
      (gcFresh312After (gcFresh310After
        (gcFresh308After machine))).regs .sp := transport.sp
  have landedRecursiveBudget : FullImageGcRecursiveStackBudget
      ((carValue.depth+1)+1) landed := by
    unfold FullImageGcRecursiveStackBudget
    rw [landedSp]
    omega
  have childRecursiveBudget : FullImageGcRecursiveStackBudget
      (carValue.depth+1) grandchild :=
    landedRecursiveBudget.afterFour grandchildSp
  have reached := transport.toChildPre.first_recursive_entry_measure compiled
    transport.landedIp
  have sourceChildren := invariant.sourceChildren reached.2.1
  obtain ⟨r,out,steps,prefixSteps,run,post⟩ :=
    finishPre.first_recursive_owned_body_post compiled transport.landedIp
      sourceChildren invariant.closed invariant.si childData
      childRecursiveBudget staticBound refines
  exact ⟨landed,r,out,steps,transport,transport.route,prefixSteps,run,post⟩

/-! ## The actual full-image cdr continuation

Offsets 315--319 are not patch sites.  The following local byte certificate
and decoder steps deliberately use the compiler-loaded runtime, rather than
the legacy `RuntimeCodeLoaded` contract whose code segment is fixed at 07c0.
-/

/-- A successful logical copy returns a pointer inside its final abstract
heap. A stopped root uses the input bound; a copied root is the newly
allocated final cell. -/
theorem copy_root_ptrInHeap
    {src : Heap} {mark base fuel : Nat} {h : Heap} {next : Nat}
    {p : Ptr} {r : CopyResult}
    (lower : base ≤ next) (rootBound : PtrInHeap base p)
    (run : copy src mark fuel h next p = some r) :
    PtrInHeap r.next r.root := by
  cases fuel with
  | zero => simp [copy] at run
  | succ fuel =>
    cases p with
    | atom symbol =>
      simp only [copy,Option.some.injEq] at run
      cases run
      exact rootBound
    | cell address =>
      by_cases old : address < mark
      · simp only [copy,if_pos old,Option.some.injEq] at run
        cases run
        exact ptrInHeap_mono lower rootBound
      · cases source : src address with
        | none => simp [copy,old,source] at run
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          cases carRun : copy src mark fuel h next car with
          | none => simp [copy,old,source,carRun] at run
          | some carResult =>
            cases cdrRun : copy src mark fuel carResult.heap
                carResult.next cdr with
            | none => simp [copy,old,source,carRun,cdrRun] at run
            | some cdrResult =>
              by_cases fresh : cdrResult.heap cdrResult.next = none ∧
                  mark ≤ cdrResult.next
              · simp only [copy,if_neg old,source,carRun,cdrRun,
                    if_pos fresh,Option.some.injEq] at run
                cases run
                change cdrResult.next < cdrResult.next + 1
                omega
              · simp [copy,old,source,carRun,cdrRun,fresh] at run

theorem buildRuntime_gcCdr_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 315 ≤ index) (upper : index < 320) :
    runtime[index]? = some (binaryByte index) := by
  have framed : runtime[index]? =
      (Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;>
      simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_gcCdr_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 315 5 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_gcCdr_value built
    (index := 315+i) (by omega) (by omega)
  have listSelected : runtime.toList[315+i]? =
      some (binaryByte (315+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (315+i),315+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (315+i) (BitVec.ofNat 8 (binaryByte (315+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem runtimeOriginalWindow_gcCdr_step_315 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 315 5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 315) :
    ArchitectureCore.Step machine (gcCdr1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 0) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (315+i)) = [0x5f] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) = some (.pop .di,1) := by
    have decoded : SectorLisp.X86.decode
        ([0x5f] ++ (fetch machine).drop 1) = some (.pop .di,1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core (.pop .di)))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

theorem runtimeOriginalWindow_gcCdr_step_316 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 315 5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 316) :
    ArchitectureCore.Step machine (RuntimeCore.execute false
      (.base (.base (.core (.push (.reg .ax))))) 1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 1) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (316+i)) = [0x50] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.push (.reg .ax),1) := by
    have decoded : SectorLisp.X86.decode
        ([0x50] ++ (fetch machine).drop 1) = some (.push (.reg .ax),1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core (.push (.reg .ax))))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

theorem runtimeOriginalWindow_gcCdr_step_317 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 315 5)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 317) :
    ArchitectureCore.Step machine (RuntimeCore.execute false
      (.base (.base (.core (.callRelative (BitVec.ofNat 16 0xfff0)))))
      3 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 2) (kept := 3) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 3).map (fun i => binaryByte (317+i)) =
      [0xe8,0xf0,0xff] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 0xfff0),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,0xf0,0xff] ++ (fetch machine).drop 3) =
          some (.callRelative (BitVec.ofNat 16 0xfff0),3) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.callRelative (BitVec.ofNat 16 0xfff0))))),3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,3,decoded,.base false _ 3 machine⟩

/-! ## The actual full-image finish entry

Raw320 POP DI and raw321 CALL 240 are another unpatched compiler-runtime
window.  These certificates intentionally retain the compiled execution
segment and do not appeal to the legacy boot-segment runtime predicate. -/

theorem buildRuntime_gcFinish_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 320 ≤ index) (upper : index < 324) :
    runtime[index]? = some (binaryByte index) := by
  have framed : runtime[index]? =
      (Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;>
      simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_gcFinish_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 320 4 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_gcFinish_value built
    (index := 320+i) (by omega) (by omega)
  have listSelected : runtime.toList[320+i]? =
      some (binaryByte (320+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (320+i),320+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (320+i) (BitVec.ofNat 8 (binaryByte (320+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem runtimeOriginalWindow_gcFinish_step_320 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 320 4)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 320) :
    ArchitectureCore.Step machine (gcFinish1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 0) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (320+i)) = [0x5f] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) = some (.pop .di,1) := by
    have decoded : SectorLisp.X86.decode
        ([0x5f] ++ (fetch machine).drop 1) = some (.pop .di,1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core (.pop .di)))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

theorem runtimeOriginalWindow_gcFinish_step_321 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 320 4)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 321) :
    ArchitectureCore.Step machine (RuntimeCore.execute false
      (.base (.base (.core (.callRelative (BitVec.ofNat 16 0xffac)))))
      3 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 1) (kept := 3) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 3).map (fun i => binaryByte (321+i)) =
      [0xe8,0xac,0xff] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 0xffac),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,0xac,0xff] ++ (fetch machine).drop 3) =
          some (.callRelative (BitVec.ofNat 16 0xffac),3) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.callRelative (BitVec.ofNat 16 0xffac))))),3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,3,decoded,.base false _ 3 machine⟩

/-! ## The actual full-image adjustment and outer return

Raw324 through raw329 are not patch sites.  Publishing their compiler-runtime
window separately avoids the false legacy assumption that the full image runs
with the boot segment as CS. -/

theorem buildRuntime_gcAdjust_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 324 ≤ index) (upper : index < 330) :
    runtime[index]? = some (binaryByte index) := by
  have framed : runtime[index]? =
      (Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;>
      simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_gcAdjust_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 324 6 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_gcAdjust_value built
    (index := 324+i) (by omega) (by omega)
  have listSelected : runtime.toList[324+i]? =
      some (binaryByte (324+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (324+i),324+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (324+i) (BitVec.ofNat 8 (binaryByte (324+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem runtimeOriginalWindow_gcAdjust_step_324 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 324 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 324) :
    ArchitectureCore.Step machine (gcAdjust1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 0) (kept := 2) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 2).map (fun i => binaryByte (324+i)) =
      [0x29,0xf0] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.alu .sub (.reg .ax) (.reg .si),2) := by
    have decoded : SectorLisp.X86.decode
        ([0x29,0xf0] ++ (fetch machine).drop 2) =
          some (.alu .sub (.reg .ax) (.reg .si),2) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.alu .sub (.reg .ax) (.reg .si))))),2) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,2,decoded,.base false _ 2 machine⟩

theorem runtimeOriginalWindow_gcAdjust_step_326 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 324 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 326) :
    ArchitectureCore.Step machine
      (SectorLisp.X86.execute (.alu .add (.reg .ax) (.reg .dx)) 2 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 2) (kept := 2) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 2).map (fun i => binaryByte (326+i)) =
      [0x01,0xd0] := by decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.alu .add (.reg .ax) (.reg .dx),2) := by
    have decoded : SectorLisp.X86.decode
        ([0x01,0xd0] ++ (fetch machine).drop 2) =
          some (.alu .add (.reg .ax) (.reg .dx),2) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core
        (.alu .add (.reg .ax) (.reg .dx))))),2) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,2,decoded,.base false _ 2 machine⟩

theorem runtimeOriginalWindow_gcAdjust_step_328 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 324 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 328) :
    ArchitectureCore.Step machine (SectorLisp.X86.execute .ret 1 machine) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 4) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (328+i)) = [0xc3] := by
    decide
  rw [bytes] at head
  have core : SectorLisp.X86.decode (fetch machine) = some (.ret,1) := by
    have decoded : SectorLisp.X86.decode
        ([0xc3] ++ (fetch machine).drop 1) = some (.ret,1) := by rfl
    rw [← head,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (.base (.base (.core .ret))),1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode
    rw [core]
  exact ⟨_,1,decoded,.base false _ 1 machine⟩

/-- The compiler-loaded raw324 adjustment is three actual architectural
steps in the full-image execution segment.  Its RET target is the real caller
word at the input SP; no outer return address is assumed. -/
theorem fullCompile_gcAdjust_steps {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 324) :
    ArchitectureCore.Steps 3 machine (gcAdjust3 machine) ∧
      (gcAdjust3 machine).ip = loadWord machine .ss (machine.regs .sp) := by
  have window0 := fullCompile_gcAdjust_originalWindow compiled loaded
  have first := runtimeOriginalWindow_gcAdjust_step_324 window0 cs ip
  have window1 : RuntimeOriginalWindowLoaded image (gcAdjust1 machine) 324 6 := by
    simpa [RuntimeOriginalWindowLoaded,gcAdjust1,SectorLisp.X86.execute,
      writeOperand,aluResult,setReg,setFlags,setIp] using window0
  have cs1 : (gcAdjust1 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcAdjust1,SectorLisp.X86.execute,writeOperand,aluResult,setReg,
      setFlags,setIp] using cs
  have ip1 : (gcAdjust1 machine).ip = BitVec.ofNat 16 326 := by
    change machine.ip+2 = _
    rw [ip]
    decide
  have second := runtimeOriginalWindow_gcAdjust_step_326 window1 cs1 ip1
  have window2 : RuntimeOriginalWindowLoaded image (gcAdjust2 machine) 324 6 := by
    simpa [RuntimeOriginalWindowLoaded,gcAdjust2,SectorLisp.X86.execute,
      writeOperand,aluResult,setReg,setFlags,setIp] using window1
  have cs2 : (gcAdjust2 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcAdjust2,SectorLisp.X86.execute,writeOperand,aluResult,setReg,
      setFlags,setIp] using cs1
  have ip2 : (gcAdjust2 machine).ip = BitVec.ofNat 16 328 := by
    change (gcAdjust1 machine).ip+2 = _
    rw [ip1]
    decide
  have third := runtimeOriginalWindow_gcAdjust_step_328 window2 cs2 ip2
  exact ⟨.succ first (.succ second (.succ third (.zero _))),
    gc_adjust_return machine⟩

/-- The machine/heap handoff needed by the actual raw315 cdr continuation.
It deliberately has no `Value` or `Represents` field: a supplied successful
copy run may stop at a retained pointer without exposing a source tree. -/
structure FullImageGcCarCdrRawHandoff (image : Image)
    (afterCar : State) (src heap : Heap) (mark base next : Nat)
    (carRoot cdr : Ptr) : Prop where
  entryIp : afterCar.ip = BitVec.ofNat 16 315
  codeSegment : afterCar.segments .cs = BitVec.ofNat 16 image.executionSegment
  stackSegment : afterCar.segments .ss = 0x7c0
  savedCdr : loadWord afterCar .ss (afterCar.regs .sp) = encodePtr cdr
  savedCar : afterCar.regs .ax = encodeGcPtr mark base carRoot
  savedCarBound : PtrInHeap next carRoot
  savedCarAllowed : C.Allowed mark base next carRoot
  sourceChildren : ∀ cell car tail, src cell = some (car,tail) →
    PtrInHeap base car ∧ PtrInHeap base tail
  closed : OldClosed src mark
  agree : OldAgree src heap base
  rootBound : PtrInHeap base cdr
  markWord : afterCar.regs .dx = encodeCell mark
  bx : afterCar.regs .bx = 2
  si : afterCar.regs .si = encodeCell base
  direction : afterCar.flags.direction = false
  stackLower : 514 ≤ (afterCar.regs .sp).toNat
  stackUpper : (afterCar.regs .sp).toNat + 3 < 32768

/-- Exactly the semantic facts additionally used by the older
representation-driven cdr layer. -/
structure FullImageFreshGcCarCdrHandoff (image : Image)
    (afterCar : State) (src heap : Heap) (mark base next : Nat)
    (carRoot cdr : Ptr) (cdrValue : Value) : Prop where
  entryIp : afterCar.ip = BitVec.ofNat 16 315
  codeSegment : afterCar.segments .cs = BitVec.ofNat 16 image.executionSegment
  stackSegment : afterCar.segments .ss = 0x7c0
  savedCdr : loadWord afterCar .ss (afterCar.regs .sp) = encodePtr cdr
  savedCar : afterCar.regs .ax = encodeGcPtr mark base carRoot
  savedCarBound : PtrInHeap next carRoot
  savedCarAllowed : C.Allowed mark base next carRoot
  sourceChildren : ∀ cell car tail, src cell = some (car,tail) →
    PtrInHeap base car ∧ PtrInHeap base tail
  closed : OldClosed src mark
  agree : OldAgree src heap base
  represents : Represents src cdr cdrValue
  rootBound : PtrInHeap base cdr
  markWord : afterCar.regs .dx = encodeCell mark
  bx : afterCar.regs .bx = 2
  si : afterCar.regs .si = encodeCell base
  direction : afterCar.flags.direction = false
  stackLower : 514 ≤ (afterCar.regs .sp).toNat
  stackUpper : (afterCar.regs .sp).toNat + 3 < 32768
  stackBudget : 512 + 4 * (cdrValue.depth+1) + 2 ≤
    (afterCar.regs .sp).toNat
  heapBudget : next + cdrValue.cells < 8192

theorem FullImageFreshGcCarCdrHandoff.toRaw
    {image : Image} {afterCar : State} {src heap : Heap}
    {mark base next : Nat} {carRoot cdr : Ptr} {cdrValue : Value}
    (handoff : FullImageFreshGcCarCdrHandoff image afterCar src heap mark base
      next carRoot cdr cdrValue) :
    FullImageGcCarCdrRawHandoff image afterCar src heap mark base next carRoot
      cdr :=
  ⟨handoff.entryIp,handoff.codeSegment,handoff.stackSegment,handoff.savedCdr,
    handoff.savedCar,handoff.savedCarBound,handoff.savedCarAllowed,
    handoff.sourceChildren,handoff.closed,handoff.agree,handoff.rootBound,
    handoff.markWord,handoff.bx,handoff.si,handoff.direction,
    handoff.stackLower,handoff.stackUpper⟩

/-- Derive the complete car-to-cdr handoff from the actual car semantic run
and its generalized machine post.  The source heap remains distinct from the
post-car destination heap: this is essential for the second logical `copy`.
No successful cdr run is an input. -/
theorem FullImageGcRecursivePost.toCarCdrHandoff
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {parent carBefore afterCar : State} {src : Heap}
    {limit reserve mark base initialNext fuel carSteps : Nat} {car cdr : Ptr}
    {carValue cdrValue : Value} {r : CopyResult}
    (carRun : copy src mark fuel src initialNext car = some r)
    (carPost : FullImageGcRecursivePost image carBefore afterCar r.heap mark
      base initialNext r.next carSteps r.root)
    (entry : FullImageGcRecursiveEntry image carBefore src mark base
      initialNext car 315)
    (parentRoom : RuntimeStackRoom semantic parent limit reserve)
    (carEntrySp : (carBefore.regs .sp).toNat + 4 =
      (parent.regs .sp).toNat)
    (sourceChildren : ∀ cell left right,
      src cell = some (left,right) →
        PtrInHeap base left ∧ PtrInHeap base right)
    (closed : OldClosed src mark)
    (cdrRepresents : Represents src cdr cdrValue)
    (cdrBound : PtrInHeap base cdr)
    (savedCdr : loadWord carBefore .ss
      (carBefore.regs .sp + BitVec.ofNat 16 2) = encodePtr cdr)
    (bx : carBefore.regs .bx = 2)
    (si : carBefore.regs .si = encodeCell base)
    (direction : carBefore.flags.direction = false)
    (stackBudget : 512 + 4 * (cdrValue.depth+1) ≤
      (carBefore.regs .sp).toNat)
    (heapBudget : r.next + cdrValue.cells < 8192) :
    FullImageFreshGcCarCdrHandoff image afterCar src r.heap mark base r.next
      r.root cdr cdrValue := by
  have frame := copy_source_prefix_frame carRun
    (stagedHeap_regionClosed entry.staged closed) entry.staged.order
    entry.staged.lower
  have agree : OldAgree src r.heap base := by
    intro cell old
    exact frame cell old
  have carRegion := C.copy_region_invariant carRun
    (stagedHeap_regionClosed entry.staged closed) entry.staged.order
    entry.staged.lower
  have carBound : PtrInHeap r.next r.root :=
    copy_root_ptrInHeap entry.staged.lower entry.rootBound carRun
  have carCallerUpper : (carBefore.regs .sp).toNat + 5 < 32768 := by
    have := parentRoom.upper
    omega
  have spNat : (afterCar.regs .sp).toNat =
      (carBefore.regs .sp).toNat + 2 := by
    rw [carPost.sp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 from by decide]
    have := entry.stackUpper
    omega
  have saved : loadWord afterCar .ss (afterCar.regs .sp) =
      encodePtr cdr := by
    rw [carPost.sp]
    exact (carPost.callerWord entry.stackSegment
      (offset := carBefore.regs .sp + BitVec.ofNat 16 2)
      (by
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        have := entry.stackUpper
        omega)
      (by
        rw [show BitVec.ofNat 16 2 = (2 : Word) from by decide,
          ← carPost.sp,spNat]
        have := carCallerUpper
        omega)).trans savedCdr
  refine ⟨carPost.returned.trans entry.returnAddress,?_,?_,saved,
    carPost.rootWord,carBound,carRegion.2.2,
    sourceChildren,closed,agree,cdrRepresents,cdrBound,?_,?_,?_,?_,?_,?_,?_,
    heapBudget⟩
  · rw [carPost.segments]
    exact entry.codeSegment
  · rw [carPost.segments]
    exact entry.stackSegment
  · exact (carPost.registers .dx (by decide) (by decide) (by decide)
      (by decide)).trans entry.markWord
  · exact (carPost.registers .bx (by decide) (by decide) (by decide)
      (by decide)).trans bx
  · exact (carPost.registers .si (by decide) (by decide) (by decide)
      (by decide)).trans si
  · exact carPost.direction.trans direction
  · rw [spNat]
    have := entry.stackLower
    omega
  · rw [spNat]
    have := carCallerUpper
    omega
  · rw [spNat]
    omega

/-- Derive the representation-free cdr handoff from the exact supplied car
run and its owned machine post.  Agreement is transported through that run;
the saved cdr is the caller word established by the concrete raw308 bodyPrefix. -/
theorem FullImageGcRecursivePost.toRawCarCdrHandoff
    {image : Image} {carBefore afterCar : State} {src h : Heap}
    {mark base initialNext fuel carSteps : Nat} {car cdr : Ptr}
    {rp : CopyResult}
    (carRun : copy src mark fuel h initialNext car = some rp)
    (carPost : FullImageGcRecursivePost image carBefore afterCar rp.heap mark
      base initialNext rp.next carSteps rp.root)
    (entry : FullImageGcRecursiveEntry image carBefore h mark base initialNext
      car 315)
    (sourceChildren : ∀ cell left right,
      src cell = some (left,right) →
        PtrInHeap base left ∧ PtrInHeap base right)
    (closed : OldClosed src mark)
    (agree : OldAgree src h base)
    (cdrBound : PtrInHeap base cdr)
    (savedCdr : loadWord carBefore .ss
      (carBefore.regs .sp+BitVec.ofNat 16 2) = encodePtr cdr)
    (bx : carBefore.regs .bx = 2)
    (si : carBefore.regs .si = encodeCell base)
    (direction : carBefore.flags.direction = false)
    (callerUpper : (carBefore.regs .sp).toNat + 5 < 32768) :
    FullImageGcCarCdrRawHandoff image afterCar src rp.heap mark base rp.next
      rp.root cdr := by
  have hClosed : OldClosed h mark :=
    source_closed_of_agreement entry.staged.order closed agree
  have frame := copy_source_prefix_frame carRun
    (stagedHeap_regionClosed entry.staged hClosed) entry.staged.order
    entry.staged.lower
  have nextAgree : OldAgree src rp.heap base := by
    intro cell old
    exact (frame cell old).trans (agree cell old)
  have carRegion := C.copy_region_invariant carRun
    (stagedHeap_regionClosed entry.staged hClosed) entry.staged.order
    entry.staged.lower
  have carBound : PtrInHeap rp.next rp.root :=
    copy_root_ptrInHeap entry.staged.lower entry.rootBound carRun
  have spNat : (afterCar.regs .sp).toNat =
      (carBefore.regs .sp).toNat+2 := by
    rw [carPost.sp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 from by decide]
    have := entry.stackUpper
    omega
  have saved : loadWord afterCar .ss (afterCar.regs .sp) = encodePtr cdr := by
    rw [carPost.sp]
    exact (carPost.callerWord entry.stackSegment
      (offset := carBefore.regs .sp+BitVec.ofNat 16 2)
      (by
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        have := entry.stackUpper
        omega)
      (by
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega)).trans savedCdr
  refine ⟨carPost.returned.trans entry.returnAddress,?_,?_,saved,
    carPost.rootWord,carBound,carRegion.2.2,sourceChildren,closed,nextAgree,
    cdrBound,?_,?_,?_,?_,?_,?_⟩
  · rw [carPost.segments]
    exact entry.codeSegment
  · rw [carPost.segments]
    exact entry.stackSegment
  · exact (carPost.registers .dx (by decide) (by decide) (by decide)
      (by decide)).trans entry.markWord
  · exact (carPost.registers .bx (by decide) (by decide) (by decide)
      (by decide)).trans bx
  · exact (carPost.registers .si (by decide) (by decide) (by decide)
      (by decide)).trans si
  · exact carPost.direction.trans direction
  · rw [spNat]
    have := entry.stackLower
    omega
  · rw [spNat]
    omega

/-- The fresh parent branch through its exact car IH yields the complete raw
cdr handoff together with the already-supplied cdr subrun. -/
theorem fullImageGc_fresh_car_raw_handoff_from_run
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
      child = gcFresh312After (gcFresh310After (gcFresh308After landed)) ∧
      ArchitectureCore.Steps 11 st child ∧
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      FullImageGcRecursiveStackBudget fuel child ∧
      FullImageGcRecursiveOwnedPost image child afterCar rp.heap mark base next
        rp.next carSteps rp.root ∧
      FullImageGcCarCdrRawHandoff image afterCar src rp.heap mark base rp.next
        rp.root cdr ∧
      FullImageGcFreshPrefixFrame st child := by
  obtain ⟨rp,rq,target,landed,child,afterCar,carSteps,found,route,landedSp,freshPre,
      childEq,childRoute,carRun,cdrRun,fresh,nextFresh,result,carOwned,prefixFrame⟩ :=
    fullImageGc_fresh_car_owned_from_run compiled sourceChildren closed notOld
      source copyRun agree entry dataBytes bx si direction stackBudget
      parentFinishRoom staticBound ih
  subst child
  have landedBudget : FullImageGcRecursiveStackBudget (fuel+1) landed := by
    unfold FullImageGcRecursiveStackBudget at stackBudget ⊢
    rw [landedSp]
    exact stackBudget
  obtain ⟨_,childEntry,_,childBx,childSi,childDirection,childBudget⟩ :=
    freshPre.childEntry compiled landedBudget
  have savedCdr := freshPre.savedCdrAtChild compiled
  have control := freshPre.steps_308_310_312_control compiled
  have callerUpper :
      ((gcFresh312After (gcFresh310After
        (gcFresh308After landed))).regs .sp).toNat+5 < 32768 := by
    rw [control.2.2.2.2]
    change (landed.regs .sp-BitVec.ofNat 16 4).toNat+5 < 32768
    rw [word_decrement_toNat (landed.regs .sp) 4 (by
      have := freshPre.stackFloor
      omega)]
    have := freshPre.stackUpper
    omega
  have raw := carOwned.post.toRawCarCdrHandoff carRun childEntry
    sourceChildren closed agree (sourceChildren a car cdr source).2 savedCdr
    childBx childSi childDirection callerUpper
  have bodyPrefix : ArchitectureCore.Steps 11 st
      (gcFresh312After (gcFresh310After (gcFresh308After landed))) := by
    simpa using gcArchitectureSteps_append route childRoute
  exact ⟨rp,rq,target,landed,_,afterCar,carSteps,found,route,rfl,bodyPrefix,carRun,
    cdrRun,fresh,nextFresh,result,childBudget,carOwned,raw,prefixFrame⟩

private theorem gcCdr_word_add_sub_two (word : Word) :
    word + BitVec.ofNat 16 2 - BitVec.ofNat 16 2 = word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem FullImageGcRecursiveOwnedPost.cdrEntryStackBudget
    {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps fuel : Nat}
    {carRoot : Ptr}
    (owned : FullImageGcRecursiveOwnedPost image carBefore afterCar heap mark
      base initialNext next carSteps carRoot)
    (budget : FullImageGcRecursiveStackBudget fuel carBefore) :
    FullImageGcRecursiveStackBudget fuel (gcCdr3 afterCar) := by
  unfold FullImageGcRecursiveStackBudget at budget ⊢
  have same : (gcCdr3 afterCar).regs .sp = carBefore.regs .sp := by
    rw [gc_cdr_regs,owned.post.sp]
    exact gcCdr_word_add_sub_two _
  rw [same]
  exact budget

/-- The compiler-loaded 315/316/317 bytes execute the actual cdr continuation.
Only the byte/segment/stack facts missing from the recursive post are supplied
by the handoff contract. -/
theorem FullImageGcRecursivePost.actualCdrRoute {text : String}
    {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps : Nat}
    {src : Heap} {carRoot cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (carPost : FullImageGcRecursivePost image carBefore afterCar heap mark base
      initialNext next carSteps carRoot)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar src heap mark base next
      carRoot cdr) :
    ArchitectureCore.Steps 3 afterCar (gcCdr3 afterCar) := by
  have window0 := fullCompile_gcCdr_originalWindow compiled carPost.runtimeWrites
  have first := runtimeOriginalWindow_gcCdr_step_315 window0
    handoff.codeSegment handoff.entryIp
  have window1 : RuntimeOriginalWindowLoaded image (gcCdr1 afterCar) 315 5 := by
    simpa [RuntimeOriginalWindowLoaded,gcCdr1,SectorLisp.X86.execute,
      setReg,setIp,readOperand] using window0
  have cs1 : (gcCdr1 afterCar).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcCdr1,SectorLisp.X86.execute,setReg,setIp,readOperand] using
      handoff.codeSegment
  have ip1 : (gcCdr1 afterCar).ip = BitVec.ofNat 16 316 := by
    change afterCar.ip+1 = BitVec.ofNat 16 316
    rw [handoff.entryIp]
    decide
  have second := runtimeOriginalWindow_gcCdr_step_316 window1 cs1 ip1
  have pushOffset : (gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2 =
      afterCar.regs .sp := by
    change afterCar.regs .sp + BitVec.ofNat 16 2 -
      BitVec.ofNat 16 2 = afterCar.regs .sp
    exact gcCdr_word_add_sub_two _
  have pushUpper : ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
      32768 := by
    rw [pushOffset]
    have := handoff.stackUpper
    omega
  let pushBefore := setReg (setIp (gcCdr1 afterCar)
      ((gcCdr1 afterCar).ip+1)) .sp
    ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2)
  have windowPushStore := window1.fullImage_stack_store
    ((fullCompile_loaderCertificate compiled).addresses.executionSegment)
    (st := pushBefore)
    (offset := (gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2)
    (value := readOperand (gcCdr1 afterCar) (.reg .ax))
    (by simpa [pushBefore,setReg,setIp,gcCdr1,SectorLisp.X86.execute,
      readOperand] using handoff.stackSegment)
    pushUpper (by omega : 315+5 ≤ 65536)
  have window2 : RuntimeOriginalWindowLoaded image (gcCdr2 afterCar) 315 5 := by
    simpa [gcCdr2,SectorLisp.X86.execute,pushBefore] using windowPushStore
  have cs2 : (gcCdr2 afterCar).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcCdr2,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,
      gcCdr1,readOperand] using handoff.codeSegment
  have ip2 : (gcCdr2 afterCar).ip = BitVec.ofNat 16 317 := by
    change (gcCdr1 afterCar).ip+1 = BitVec.ofNat 16 317
    rw [ip1]
    decide
  have third := runtimeOriginalWindow_gcCdr_step_317 window2 cs2 ip2
  exact .succ first (.succ second (.succ third (.zero _)))

/-- The two actual full-image stack stores save the mapped car and install the
return address 320.  Unlike the legacy cdr resource contract, this theorem
does not constrain CS to the boot segment. -/
theorem FullImageGcCarCdrRawHandoff.savedWords
    {image : Image} {afterCar : State} {heap : Heap}
    {src : Heap} {mark base next : Nat} {cdr : Ptr}
    (handoff : FullImageGcCarCdrRawHandoff image afterCar src heap mark base next
      carRoot cdr) :
    loadWord (gcCdr3 afterCar) .ss ((gcCdr3 afterCar).regs .sp) =
        BitVec.ofNat 16 320 ∧
      loadWord (gcCdr3 afterCar) .ss (afterCar.regs .sp) =
        afterCar.regs .ax := by
  have dec := word_decrement_toNat (afterCar.regs .sp) 2 (by
    have := handoff.stackLower
    omega)
  have apart : WordApart
      (physical (afterCar.segments .ss) (afterCar.regs .sp))
      (physical (afterCar.segments .ss)
        (afterCar.regs .sp-BitVec.ofNat 16 2)) := by
    apply wordApart_symm
    apply wordApart_of_lt
    · rw [handoff.stackSegment,physical_boot_toNat,dec]
      have lower := handoff.stackLower
      omega
    · rw [handoff.stackSegment,physical_boot_toNat]
      have lower := handoff.stackLower
      omega
    · rw [handoff.stackSegment,physical_boot_toNat,physical_boot_toNat,dec]
      have lower := handoff.stackLower
      omega
  have sp := gc_cdr_regs afterCar .sp
  change read16 (gcCdr3 afterCar).memory
      (physical ((gcCdr3 afterCar).segments .ss)
        ((gcCdr3 afterCar).regs .sp)) = BitVec.ofNat 16 320 ∧
    read16 (gcCdr3 afterCar).memory
      (physical ((gcCdr3 afterCar).segments .ss) (afterCar.regs .sp)) =
        afterCar.regs .ax
  rw [gc_cdr_segments,sp,gc_cdr_memory afterCar handoff.entryIp]
  refine ⟨write16_at _ _ _,?_⟩
  rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2]
  exact write16_at _ _ _

/-- The concrete POP/PUSH/CALL continuation preserves the staged heap and
both full-image executable views and establishes the recursive cdr entry. -/
theorem FullImageGcRecursivePost.buildCdrEntry {text : String}
    {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps : Nat}
    {src : Heap} {carRoot cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (carPost : FullImageGcRecursivePost image carBefore afterCar heap mark base
      initialNext next carSteps carRoot)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar src heap mark base next
      carRoot cdr)
    (childData : DataBytesLoaded image (gcCdr3 afterCar)) :
    FullImageGcRecursiveEntry image (gcCdr3 afterCar) heap mark base next cdr
      320 := by
  have stage1 : StagedHeap (gcCdr1 afterCar) heap mark base next :=
    stagedHeap_frame carPost.staged rfl rfl rfl
  have sp1 : (gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2 =
      afterCar.regs .sp := by
    change afterCar.regs .sp+BitVec.ofNat 16 2-BitVec.ofNat 16 2 =
      afterCar.regs .sp
    exact gcCdr_word_add_sub_two _
  have pushUpper : (afterCar.regs .sp).toNat+1 < 32768 := by
    have := handoff.stackUpper
    omega
  let pushBefore := setReg (setIp (gcCdr1 afterCar)
      ((gcCdr1 afterCar).ip+1)) .sp ((gcCdr1 afterCar).regs .sp-2)
  have stagePushBefore : StagedHeap pushBefore heap mark base next :=
    stagedHeap_frame stage1 rfl rfl (by
      simp [pushBefore,setReg,setIp])
  have pushLayout : FullImageDataStackWordLayout pushBefore
      ((gcCdr1 afterCar).regs .sp-2) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [pushBefore,setReg,setIp] using stage1.ds
    · simpa [pushBefore,setReg,setIp,gcCdr1,SectorLisp.X86.execute,
        readOperand] using handoff.stackSegment
    · change 512 ≤ ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp1]
      have := handoff.stackLower
      omega
    · change ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp1]
      exact pushUpper
  have stagePushStore := fullImageDataStack_stagedHeap_store stagePushBefore
    pushLayout (readOperand (gcCdr1 afterCar) (.reg .ax))
  have stage2 : StagedHeap (gcCdr2 afterCar) heap mark base next := by
    exact stagedHeap_frame stagePushStore rfl rfl rfl
  have sp2 : (gcCdr2 afterCar).regs .sp = afterCar.regs .sp := by
    change afterCar.regs .sp+BitVec.ofNat 16 2-BitVec.ofNat 16 2 =
      afterCar.regs .sp
    exact gcCdr_word_add_sub_two _
  have dec := word_decrement_toNat (afterCar.regs .sp) 2 (by
    have := handoff.stackLower
    omega)
  have callUpper : (afterCar.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768 := by
    rw [dec]
    have := handoff.stackUpper
    omega
  let callBefore := setReg (setIp (gcCdr2 afterCar)
      ((gcCdr2 afterCar).ip+3)) .sp ((gcCdr2 afterCar).regs .sp-2)
  have stageCallBefore : StagedHeap callBefore heap mark base next :=
    stagedHeap_frame stage2 rfl rfl (by
      simp [callBefore,setReg,setIp])
  have callLayout : FullImageDataStackWordLayout callBefore
      ((gcCdr2 afterCar).regs .sp-2) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [callBefore,setReg,setIp] using stage2.ds
    · simpa [callBefore,setReg,setIp,gcCdr2,gcCdr1,
        SectorLisp.X86.execute,storeWord,setMemory,readOperand]
        using handoff.stackSegment
    · change 512 ≤ ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2]
      change 512 ≤ (afterCar.regs .sp-BitVec.ofNat 16 2).toNat
      rw [dec]
      have := handoff.stackLower
      omega
    · change ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp2]
      exact callUpper
  have stageCallStore := fullImageDataStack_stagedHeap_store stageCallBefore
    callLayout ((gcCdr2 afterCar).ip+3)
  have stage3 : StagedHeap (gcCdr3 afterCar) heap mark base next := by
    exact stagedHeap_frame stageCallStore rfl rfl rfl
  have runtime1 : RuntimePatchesLoaded image (gcCdr1 afterCar) := by
    simpa [RuntimePatchesLoaded,gcCdr1,SectorLisp.X86.execute,setReg,setIp,
      readOperand] using carPost.runtimeWrites
  have runtimePushStore := runtime1.fullImage_stack_store compiled
    (st := pushBefore) (offset := (gcCdr1 afterCar).regs .sp-2)
    (value := readOperand (gcCdr1 afterCar) (.reg .ax))
    (by simpa [pushBefore,setReg,setIp,gcCdr1,SectorLisp.X86.execute,
      readOperand] using handoff.stackSegment)
    (by
      change ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp1]
      exact pushUpper)
  have runtime2 : RuntimePatchesLoaded image (gcCdr2 afterCar) := by
    simpa [RuntimePatchesLoaded,gcCdr2,SectorLisp.X86.execute,pushBefore]
      using runtimePushStore
  have runtimeCallStore := runtime2.fullImage_stack_store compiled
    (st := callBefore) (offset := (gcCdr2 afterCar).regs .sp-2)
    (value := (gcCdr2 afterCar).ip+3)
    (by simpa [callBefore,setReg,setIp,gcCdr2,gcCdr1,
      SectorLisp.X86.execute,storeWord,setMemory,readOperand]
      using handoff.stackSegment)
    (by
      change ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp2]
      exact callUpper)
  have runtime3 : RuntimePatchesLoaded image (gcCdr3 afterCar) := by
    intro offset byte member
    change (storeWord callBefore .ss ((gcCdr2 afterCar).regs .sp-2)
      ((gcCdr2 afterCar).ip+3)).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 offset)) = byte
    exact runtimeCallStore offset byte member
  have code1 : CodeBytesLoaded image (gcCdr1 afterCar) := by
    simpa [CodeBytesLoaded,gcCdr1,SectorLisp.X86.execute,setReg,setIp,
      readOperand] using carPost.nativeCode
  have codePushStore := code1.fullImage_stack_store compiled
    (st := pushBefore) (offset := (gcCdr1 afterCar).regs .sp-2)
    (value := readOperand (gcCdr1 afterCar) (.reg .ax))
    (by simpa [pushBefore,setReg,setIp,gcCdr1,SectorLisp.X86.execute,
      readOperand] using handoff.stackSegment)
    (by
      change ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp1]
      exact pushUpper)
  have code2 : CodeBytesLoaded image (gcCdr2 afterCar) := by
    simpa [CodeBytesLoaded,gcCdr2,SectorLisp.X86.execute,pushBefore]
      using codePushStore
  have codeCallStore := code2.fullImage_stack_store compiled
    (st := callBefore) (offset := (gcCdr2 afterCar).regs .sp-2)
    (value := (gcCdr2 afterCar).ip+3)
    (by simpa [callBefore,setReg,setIp,gcCdr2,gcCdr1,
      SectorLisp.X86.execute,storeWord,setMemory,readOperand]
      using handoff.stackSegment)
    (by
      change ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp2]
      exact callUpper)
  have code3 : CodeBytesLoaded image (gcCdr3 afterCar) := by
    intro i byte selected
    change (storeWord callBefore .ss ((gcCdr2 afterCar).regs .sp-2)
      ((gcCdr2 afterCar).ip+3)).memory
        (physical (BitVec.ofNat 16 image.executionSegment)
          (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte
    exact codeCallStore i byte selected
  have words := handoff.savedWords
  refine ⟨stage3,runtime3,code3,childData,?_,?_,handoff.rootBound,?_,?_,?_,?_,?_,?_,
    words.1⟩
  · change (gcCdr2 afterCar).ip+3+BitVec.ofNat 16 0xfff0 =
      BitVec.ofNat 16 304
    have ip2 : (gcCdr2 afterCar).ip = BitVec.ofNat 16 317 := by
      simp [gcCdr2,gcCdr1,SectorLisp.X86.execute,setReg,setIp,storeWord,
        setMemory,readOperand,handoff.entryIp]
    rw [ip2]
    decide
  · rw [gc_cdr_regs]
    exact handoff.savedCdr
  · rw [gc_cdr_regs]
    exact handoff.markWord
  · rw [gc_cdr_segments]
    exact handoff.codeSegment
  · rw [gc_cdr_segments]
    exact carPost.staged.ds
  · rw [gc_cdr_segments]
    exact handoff.stackSegment
  · rw [gc_cdr_regs,dec]
    have := handoff.stackLower
    omega
  · rw [gc_cdr_regs,dec]
    have := handoff.stackUpper
    omega

/-- Representation-free owner contract at the actual cdr recursive entry. -/
structure FullImageGcCdrRawTransport (image : Image)
    (afterCar child : State) (src heap : Heap) (mark base next : Nat)
    (carRoot cdr : Ptr) : Prop where
  route : ArchitectureCore.Steps 3 afterCar child
  entry : FullImageGcRecursiveEntry image child heap mark base next cdr 320
  sourceChildren : ∀ cell car tail, src cell = some (car,tail) →
    PtrInHeap base car ∧ PtrInHeap base tail
  closed : OldClosed src mark
  agree : OldAgree src heap base
  savedCar : afterCar.regs .ax = encodeGcPtr mark base carRoot
  savedCarBound : PtrInHeap next carRoot
  savedCarAllowed : C.Allowed mark base next carRoot
  savedCarWord : loadWord child .ss
    (child.regs .sp+BitVec.ofNat 16 2) = encodeGcPtr mark base carRoot
  savedCarUpper : (child.regs .sp).toNat + 3 < 32768
  bx : child.regs .bx = 2
  si : child.regs .si = encodeCell base
  direction : child.flags.direction = false
  entryIp : afterCar.ip=315

/-- Package the raw handoff into the concrete POP/PUSH/CALL cdr entry. -/
theorem FullImageGcRecursivePost.buildRawCdrTransport {text : String}
    {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps : Nat}
    {src : Heap} {carRoot cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (carPost : FullImageGcRecursivePost image carBefore afterCar heap mark base
      initialNext next carSteps carRoot)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar src heap mark base
      next carRoot cdr)
    (childData : DataBytesLoaded image (gcCdr3 afterCar)) :
    FullImageGcCdrRawTransport image afterCar (gcCdr3 afterCar) src heap mark
      base next carRoot cdr := by
  have dec := word_decrement_toNat (afterCar.regs .sp) 2 (by
    have := handoff.stackLower
    omega)
  refine ⟨carPost.actualCdrRoute compiled handoff,
    carPost.buildCdrEntry compiled handoff childData,handoff.sourceChildren,
    handoff.closed,handoff.agree,handoff.savedCar,handoff.savedCarBound,
    handoff.savedCarAllowed,?_,?_,?_,?_,?_,handoff.entryIp⟩
  · have words := handoff.savedWords
    have cancel : afterCar.regs .sp-BitVec.ofNat 16 2+
        BitVec.ofNat 16 2 = afterCar.regs .sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,dec]
      simp only [BitVec.toNat_ofNat]
      have := handoff.stackLower
      have bound := (afterCar.regs .sp).isLt
      omega
    rw [gc_cdr_regs]
    change loadWord (gcCdr3 afterCar) .ss
      (afterCar.regs .sp-BitVec.ofNat 16 2+BitVec.ofNat 16 2) = _
    rw [cancel]
    exact words.2.trans handoff.savedCar
  · rw [gc_cdr_regs,dec]
    have := handoff.stackUpper
    omega
  · rw [gc_cdr_regs]
    exact handoff.bx
  · rw [gc_cdr_regs]
    exact handoff.si
  · exact handoff.direction

theorem FullImageGcCdrRawTransport.recursiveRootPost
    {image : Image} {afterCar child : State} {src heap : Heap}
    {mark base next fuel : Nat} {carRoot cdr : Ptr} {r : CopyResult}
    (transport : FullImageGcCdrRawTransport image afterCar child src heap mark
      base next carRoot cdr)
    (run : copy src mark fuel heap next cdr = some r) :
    next ≤ r.next ∧
      PtrInHeap r.next carRoot ∧ C.Allowed mark base r.next carRoot ∧
      PtrInHeap r.next r.root ∧ C.Allowed mark base r.next r.root := by
  have heapClosed : OldClosed heap mark :=
    source_closed_of_agreement transport.entry.staged.order transport.closed
      transport.agree
  have region := C.copy_region_invariant run
    (stagedHeap_regionClosed transport.entry.staged heapClosed)
    transport.entry.staged.order transport.entry.staged.lower
  exact ⟨region.1,ptrInHeap_mono region.1 transport.savedCarBound,
    C.allowed_mono region.1 transport.savedCarAllowed,
    copy_root_ptrInHeap transport.entry.staged.lower transport.entry.rootBound
      run,region.2.2⟩

/-- The exact owner contract at the cdr handoff after a completed car call.
The indices make the candidate (`cdr`), machine state (`child`), input heap,
and allocation frontier (`next`) explicit.  The three continuation Steps are
the full-image counterparts of raw315 POP DI, raw316 PUSH AX, and raw317 CALL;
they must not be recovered from the legacy CS=0x07c0 runtime contract. -/
structure FullImageFreshGcCdrTransport (image : Image)
    (afterCar child : State) (src heap : Heap) (mark base next : Nat)
    (carRoot cdr : Ptr) (cdrValue : Value) : Prop where
  route : ArchitectureCore.Steps 3 afterCar child
  entry : FullImageGcRecursiveEntry image child heap mark base next cdr 320
  sourceChildren : ∀ cell car tail, src cell = some (car,tail) →
    PtrInHeap base car ∧ PtrInHeap base tail
  closed : OldClosed src mark
  agree : OldAgree src heap base
  represents : Represents src cdr cdrValue
  savedCar : afterCar.regs .ax = encodeGcPtr mark base carRoot
  savedCarBound : PtrInHeap next carRoot
  savedCarAllowed : C.Allowed mark base next carRoot
  savedCarWord : loadWord child .ss
    (child.regs .sp + BitVec.ofNat 16 2) = encodeGcPtr mark base carRoot
  savedCarUpper : (child.regs .sp).toNat + 3 < 32768
  bx : child.regs .bx = 2
  si : child.regs .si = encodeCell base
  direction : child.flags.direction = false
  stackBudget : 512 + 4 * (cdrValue.depth+1) ≤ (child.regs .sp).toNat
  heapBudget : next + cdrValue.cells < 8192
  entryIp : afterCar.ip=315

theorem FullImageFreshGcCdrTransport.toRaw
    {image : Image} {afterCar child : State} {src heap : Heap}
    {mark base next : Nat} {carRoot cdr : Ptr} {cdrValue : Value}
    (transport : FullImageFreshGcCdrTransport image afterCar child src heap
      mark base next carRoot cdr cdrValue) :
    FullImageGcCdrRawTransport image afterCar child src heap mark base next
      carRoot cdr :=
  ⟨transport.route,transport.entry,transport.sourceChildren,transport.closed,
    transport.agree,transport.savedCar,transport.savedCarBound,
    transport.savedCarAllowed,transport.savedCarWord,transport.savedCarUpper,
    transport.bx,transport.si,transport.direction,transport.entryIp⟩

/-- Package the proved full-image cdr entry with the semantic handoff facts. -/
theorem FullImageGcRecursivePost.buildCdrTransport {text : String}
    {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps : Nat}
    {src : Heap} {carRoot cdr : Ptr} {cdrValue : Value}
    (compiled : Full.compile text = .ok image)
    (carPost : FullImageGcRecursivePost image carBefore afterCar heap mark base
      initialNext next carSteps carRoot)
    (handoff : FullImageFreshGcCarCdrHandoff image afterCar src heap mark base next
      carRoot cdr cdrValue)
    (childData : DataBytesLoaded image (gcCdr3 afterCar)) :
    FullImageFreshGcCdrTransport image afterCar (gcCdr3 afterCar) src heap mark base
      next carRoot cdr cdrValue := by
  have dec := word_decrement_toNat (afterCar.regs .sp) 2 (by
    have := handoff.stackLower
    omega)
  let raw := handoff.toRaw
  refine ⟨carPost.actualCdrRoute compiled raw,
    carPost.buildCdrEntry compiled raw childData,handoff.sourceChildren,
    handoff.closed,handoff.agree,handoff.represents,handoff.savedCar,
    handoff.savedCarBound,handoff.savedCarAllowed,?_,?_,?_,?_,?_,?_,handoff.heapBudget,handoff.entryIp⟩
  · have words := raw.savedWords
    have cancel : afterCar.regs .sp-BitVec.ofNat 16 2+
        BitVec.ofNat 16 2 = afterCar.regs .sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,dec]
      simp only [BitVec.toNat_ofNat]
      have := handoff.stackLower
      have bound := (afterCar.regs .sp).isLt
      omega
    rw [gc_cdr_regs]
    change loadWord (gcCdr3 afterCar) .ss
      (afterCar.regs .sp-BitVec.ofNat 16 2+BitVec.ofNat 16 2) = _
    rw [cancel]
    exact words.2.trans handoff.savedCar
  · rw [gc_cdr_regs,dec]
    have := handoff.stackUpper
    omega
  · rw [gc_cdr_regs]
    exact handoff.bx
  · rw [gc_cdr_regs]
    exact handoff.si
  · exact handoff.direction
  · rw [gc_cdr_regs,dec]
    have := handoff.stackBudget
    omega

/-- The owned car post transports the compiled data image through the actual
POP/PUSH/CALL cdr bodyPrefix.  The two writes are framed as lower-half stack
stores; their ≥4096 floor follows from the owned recursive-entry floor and
the proved two-byte return adjustment, rather than from a successful cdr
history. -/
theorem FullImageGcRecursiveOwnedPost.dataBytes_afterCdrPrefix
    {text : String} {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps : Nat}
    {src : Heap} {carRoot cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (owned : FullImageGcRecursiveOwnedPost image carBefore afterCar heap mark
      base initialNext next carSteps carRoot)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar src heap mark base
      next carRoot cdr) :
    DataBytesLoaded image (gcCdr3 afterCar) := by
  have afterSp : (afterCar.regs .sp).toNat =
      (carBefore.regs .sp).toNat + 2 := by
    have lower := handoff.stackLower
    rw [owned.post.sp,BitVec.toNat_add] at lower
    change 514 ≤ ((carBefore.regs .sp).toNat + 2) % 65536 at lower
    have noWrap : (carBefore.regs .sp).toNat + 2 < 65536 := by
      by_cases h : (carBefore.regs .sp).toNat + 2 < 65536
      · exact h
      · have edge : (carBefore.regs .sp).toNat = 65534 ∨
            (carBefore.regs .sp).toNat = 65535 := by
          have beforeBound := (carBefore.regs .sp).isLt
          omega
        rcases edge with edge | edge
        · rw [edge] at lower
          omega
        · rw [edge] at lower
          omega
    rw [owned.post.sp]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt noWrap
  have sp1 : (gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2 =
      afterCar.regs .sp := by
    change afterCar.regs .sp+BitVec.ofNat 16 2-BitVec.ofNat 16 2 = _
    exact gcCdr_word_add_sub_two _
  let pushBefore := setReg (setIp (gcCdr1 afterCar)
      ((gcCdr1 afterCar).ip+1)) .sp ((gcCdr1 afterCar).regs .sp-2)
  have pushLayout : FullImageDataStackWordLayout pushBefore
      ((gcCdr1 afterCar).regs .sp-2) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [pushBefore,setReg,setIp,gcCdr1,SectorLisp.X86.execute,
        readOperand] using owned.post.staged.ds
    · simpa [pushBefore,setReg,setIp,gcCdr1,SectorLisp.X86.execute,
        readOperand] using handoff.stackSegment
    · change 512 ≤ ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp1]
      have := handoff.stackLower
      omega
    · change ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp1]
      have := handoff.stackUpper
      omega
  have data1 : DataBytesLoaded image (gcCdr1 afterCar) := by
    simpa [DataBytesLoaded,gcCdr1,SectorLisp.X86.execute,setReg,setIp,
      readOperand] using owned.dataBytes
  have dataPushBefore : DataBytesLoaded image pushBefore := by
    simpa [DataBytesLoaded,pushBefore,setReg,setIp] using data1
  have dataPushStore := dataPushBefore.fullImage_stack_store compiled
    (offset := (gcCdr1 afterCar).regs .sp-2)
    (value := readOperand (gcCdr1 afterCar) (.reg .ax)) pushLayout (by
    have sp1Nat := congrArg BitVec.toNat sp1
    change 4096 ≤
      ((gcCdr1 afterCar).regs .sp-BitVec.ofNat 16 2).toNat
    rw [sp1Nat,afterSp]
    have := owned.entryStackFloor
    omega)
  have data2 : DataBytesLoaded image (gcCdr2 afterCar) := by
    simpa [DataBytesLoaded,gcCdr2,SectorLisp.X86.execute,pushBefore]
      using dataPushStore
  have sp2 : (gcCdr2 afterCar).regs .sp = afterCar.regs .sp := by
    change afterCar.regs .sp+BitVec.ofNat 16 2-BitVec.ofNat 16 2 = _
    exact gcCdr_word_add_sub_two _
  have dec := word_decrement_toNat (afterCar.regs .sp) 2 (by
    have := handoff.stackLower
    omega)
  let callBefore := setReg (setIp (gcCdr2 afterCar)
      ((gcCdr2 afterCar).ip+3)) .sp ((gcCdr2 afterCar).regs .sp-2)
  have callLayout : FullImageDataStackWordLayout callBefore
      ((gcCdr2 afterCar).regs .sp-2) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [callBefore,setReg,setIp,gcCdr2,gcCdr1,
        SectorLisp.X86.execute,storeWord,setMemory,readOperand]
        using owned.post.staged.ds
    · simpa [callBefore,setReg,setIp,gcCdr2,gcCdr1,
        SectorLisp.X86.execute,storeWord,setMemory,readOperand]
        using handoff.stackSegment
    · change 512 ≤ ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2,dec]
      have := handoff.stackLower
      omega
    · change ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat+1 <
        32768
      rw [sp2,dec]
      have := handoff.stackUpper
      omega
  have dataCallBefore : DataBytesLoaded image callBefore := by
    simpa [DataBytesLoaded,callBefore,setReg,setIp] using data2
  have dataCallStore := dataCallBefore.fullImage_stack_store compiled
    (offset := (gcCdr2 afterCar).regs .sp-2)
    (value := (gcCdr2 afterCar).ip+3) callLayout (by
    change 4096 ≤
      ((gcCdr2 afterCar).regs .sp-BitVec.ofNat 16 2).toNat
    rw [sp2,dec,afterSp]
    have := owned.entryStackFloor
    omega)
  intro i byte member
  change (storeWord callBefore .ss ((gcCdr2 afterCar).regs .sp-2)
    ((gcCdr2 afterCar).ip+3)).memory
      (physical (BitVec.ofNat 16 image.layout.segment)
        (BitVec.ofNat 16 i)) = byte
  exact dataCallStore i byte member

/-- The cdr entry inherits the strengthened recursive floor from the owned
car call.  The concrete POP/PUSH/CALL endpoint restores exactly the caller
SP, so no modular wrap is hidden in this handoff. -/
theorem FullImageGcRecursiveOwnedPost.cdrEntryStackFloor
    {image : Image} {carBefore afterCar : State}
    {heap : Heap} {mark base initialNext next carSteps : Nat}
    {carRoot : Ptr}
    (owned : FullImageGcRecursiveOwnedPost image carBefore afterCar heap mark
      base initialNext next carSteps carRoot)
    (afterLower : 514 ≤ (afterCar.regs .sp).toNat) :
    16416 ≤ ((gcCdr3 afterCar).regs .sp).toNat := by
  have afterSp : (afterCar.regs .sp).toNat =
      (carBefore.regs .sp).toNat + 2 := by
    have lower := afterLower
    rw [owned.post.sp,BitVec.toNat_add] at lower
    change 514 ≤ ((carBefore.regs .sp).toNat + 2) % 65536 at lower
    have noWrap : (carBefore.regs .sp).toNat + 2 < 65536 := by
      by_cases h : (carBefore.regs .sp).toNat + 2 < 65536
      · exact h
      · have edge : (carBefore.regs .sp).toNat = 65534 ∨
            (carBefore.regs .sp).toNat = 65535 := by
          have beforeBound := (carBefore.regs .sp).isLt
          omega
        rcases edge with edge | edge
        · rw [edge] at lower
          omega
        · rw [edge] at lower
          omega
    rw [owned.post.sp]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt noWrap
  have dec := word_decrement_toNat (afterCar.regs .sp) 2 (by omega)
  rw [gc_cdr_regs,dec,afterSp]
  exact owned.entryStackFloor

/-- Execute the exact supplied cdr subrun through the representation-free
handoff and the predecessor-fuel induction hypothesis. -/
theorem FullImageGcRecursiveOwnedPost.secondRawCdrOwnedFromRun
    {text : String} {image : Image} {carBefore afterCar : State}
    {src heap : Heap} {mark base initialNext next carSteps fuel : Nat}
    {carRoot cdr : Ptr} {rq : CopyResult}
    (compiled : Full.compile text = .ok image)
    (carOwned : FullImageGcRecursiveOwnedPost image carBefore afterCar heap
      mark base initialNext next carSteps carRoot)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar src heap mark base
      next carRoot cdr)
    (cdrRun : copy src mark fuel heap next cdr = some rq)
    (cdrBudget : FullImageGcRecursiveStackBudget fuel (gcCdr3 afterCar))
    (finishRoom : rq.next + 1 < 8192)
    (staticBound : image.initialHeap.size ≤ base)
    (ih : FullImageGcMachineRefinesWithFinishAt image fuel) :
    ∃ out steps,
      FullImageGcCdrRawTransport image afterCar (gcCdr3 afterCar) src heap
        mark base next carRoot cdr ∧
      FullImageGcRecursiveOwnedPost image (gcCdr3 afterCar) out rq.heap mark
        base next rq.next steps rq.root := by
  have childData : DataBytesLoaded image (gcCdr3 afterCar) :=
    carOwned.dataBytes_afterCdrPrefix compiled handoff
  let transport := carOwned.post.buildRawCdrTransport compiled handoff childData
  have capacity : rq.next < 8192 := by omega
  obtain ⟨out,steps,owned⟩ := ih transport.sourceChildren transport.closed
    cdrRun transport.agree transport.entry transport.bx transport.si
    transport.direction cdrBudget capacity childData finishRoom staticBound
  exact ⟨out,steps,transport,owned⟩

/-- Both predecessor-fuel recursive calls in a fresh parent are now driven by
the exact car/cdr subruns extracted from that parent run. -/
theorem fullImageGc_fresh_children_owned_from_run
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
    ∃ rp rq child afterCar carSteps afterCdr cdrSteps,
      ArchitectureCore.Steps 11 st child ∧
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      FullImageGcRecursiveOwnedPost image child afterCar rp.heap mark base next
        rp.next carSteps rp.root ∧
      FullImageGcCdrRawTransport image afterCar (gcCdr3 afterCar) src rp.heap
        mark base rp.next rp.root cdr ∧
      FullImageGcRecursiveOwnedPost image (gcCdr3 afterCar) afterCdr rq.heap
        mark base rp.next rq.next cdrSteps rq.root ∧
      FullImageGcFreshPrefixFrame st child := by
  obtain ⟨rp,rq,target,landed,child,afterCar,carSteps,found,route,childEq,
      bodyPrefix,carRun,cdrRun,fresh,nextFresh,result,childBudget,carOwned,
      rawHandoff,prefixFrame⟩ :=
    fullImageGc_fresh_car_raw_handoff_from_run compiled sourceChildren closed
      notOld source copyRun agree entry dataBytes bx si direction stackBudget
      parentFinishRoom staticBound ih
  have cdrBudget := carOwned.cdrEntryStackBudget childBudget
  have cdrFinishRoom : rq.next + 1 < 8192 := by
    rw [result] at parentFinishRoom
    change rq.next+1+1 < 8192 at parentFinishRoom
    omega
  obtain ⟨afterCdr,cdrSteps,rawTransport,cdrOwned⟩ :=
    carOwned.secondRawCdrOwnedFromRun compiled rawHandoff cdrRun cdrBudget
      cdrFinishRoom staticBound ih
  exact ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,bodyPrefix,carRun,cdrRun,
    fresh,nextFresh,result,carOwned,rawTransport,cdrOwned,prefixFrame⟩

/-- The cdr transport supplies a genuine well-founded measure at the actual
post-car allocation frontier. -/
theorem FullImageFreshGcCdrTransport.measure
    {image : Image} {afterCar child : State} {src heap : Heap}
    {mark base next : Nat} {carRoot cdr : Ptr} {cdrValue : Value}
    (transport : FullImageFreshGcCdrTransport image afterCar child src heap
      mark base next carRoot cdr cdrValue) :
    FullImageGcRecursiveMeasure src cdr next (cdrValue.depth+1)
      (child.regs .sp).toNat :=
  fullImage_recursiveMeasure_of_represents transport.represents
    transport.stackBudget transport.heapBudget

/-- The actual second recursive run supplies the two semantic facts needed by
the post-cdr Cons continuation: its root is both heap-bounded and admitted by
the staged relocation region.  Neither fact is delegated to opaque machine
transport. -/
theorem FullImageFreshGcCdrTransport.recursiveRootPost
    {image : Image} {afterCar child : State} {src heap : Heap}
    {mark base next : Nat} {carRoot cdr : Ptr} {cdrValue : Value} {r : CopyResult}
    (transport : FullImageFreshGcCdrTransport image afterCar child src heap
      mark base next carRoot cdr cdrValue)
    (run : copy src mark (cdrValue.depth+1) heap next cdr = some r) :
    next ≤ r.next ∧
      PtrInHeap r.next carRoot ∧ C.Allowed mark base r.next carRoot ∧
      PtrInHeap r.next r.root ∧ C.Allowed mark base r.next r.root := by
  have heapClosed : OldClosed heap mark :=
    source_closed_of_agreement transport.entry.staged.order transport.closed
      transport.agree
  have region := C.copy_region_invariant run
    (stagedHeap_regionClosed transport.entry.staged heapClosed)
    transport.entry.staged.order transport.entry.staged.lower
  exact ⟨region.1,ptrInHeap_mono region.1 transport.savedCarBound,
    C.allowed_mono region.1 transport.savedCarAllowed,
    copy_root_ptrInHeap transport.entry.staged.lower transport.entry.rootBound run,
    region.2.2⟩

/-- A returned full-image cdr child executes the actual raw320 POP and raw321
CALL.  The endpoint is the concrete Cons entry at raw240, using only the
compiler runtime window carried through the generalized recursive post. -/
theorem FullImageGcRecursivePost.actualFinishEntry {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot) :
    ArchitectureCore.Steps 2 afterCdr (gcFinish2 afterCdr) ∧
      (gcFinish2 afterCdr).ip = BitVec.ofNat 16 240 := by
  have window0 := fullCompile_gcFinish_originalWindow compiled
    cdrPost.runtimeWrites
  have ip0 : afterCdr.ip = BitVec.ofNat 16 320 :=
    cdrPost.returned.trans transport.entry.returnAddress
  have cs0 : afterCdr.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [cdrPost.segments]
    exact transport.entry.codeSegment
  have first := runtimeOriginalWindow_gcFinish_step_320 window0 cs0 ip0
  have window1 : RuntimeOriginalWindowLoaded image (gcFinish1 afterCdr) 320 4 := by
    simpa [RuntimeOriginalWindowLoaded,gcFinish1,SectorLisp.X86.execute,
      setReg,setIp,readOperand] using window0
  have cs1 : (gcFinish1 afterCdr).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFinish1,SectorLisp.X86.execute,setReg,setIp,readOperand] using cs0
  have ip1 : (gcFinish1 afterCdr).ip = BitVec.ofNat 16 321 := by
    change afterCdr.ip+1 = BitVec.ofNat 16 321
    rw [ip0]
    decide
  have second := runtimeOriginalWindow_gcFinish_step_321 window1 cs1 ip1
  refine ⟨.succ first (.succ second (.zero _)),?_⟩
  change (gcFinish1 afterCdr).ip+3+BitVec.ofNat 16 0xffac =
    BitVec.ofNat 16 240
  rw [ip1]
  decide

/-- The patched Cons call reached by the post-cdr continuation.  Keeping this
endpoint state-parametric is important: unlike `fullCompileRuntimePatchAfter`,
it does not replace the actual recursive machine by `loadBiosImage`. -/
def fullImageGcFinishConsPatchAfter (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false
    (.jumpRelative (BitVec.ofNat 16 (target+65536-(240+3)))) 3 machine

def fullImageGcFinishConsAfterCmp (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsCmpInstruction 4
    (fullImageGcFinishConsPatchAfter (gcFinish2 machine) target)

def fullImageGcFinishConsAfterGuardBranch (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (fullImageGcFinishConsAfterCmp machine target)

def fullImageGcFinishConsAfterGuardSkip (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardSkipInstruction 3
    (fullImageGcFinishConsAfterGuardBranch machine target)

def fullImageGcFinishConsAfterHeapCmp (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsHeapCmpInstruction 4
    (fullImageGcFinishConsAfterGuardSkip machine target)

def fullImageGcFinishConsAfterHeapBranch (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false nativeConsHeapBranchInstruction 2
    (fullImageGcFinishConsAfterHeapCmp machine target)

def fullImageGcFinishConsAfterHeapSkip (machine : State) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardSkipInstruction 3
    (fullImageGcFinishConsAfterHeapBranch machine target)

private theorem fullImageGcFinishConsAfterHeapSkip_memory
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).memory =
      (gcFinish2 machine).memory := by
  rw [fullImageGcFinishConsAfterHeapSkip,
    fullImageGcFinishConsAfterHeapBranch,
    fullImageGcFinishConsAfterHeapCmp,
    fullImageGcFinishConsAfterGuardSkip,
    fullImageGcFinishConsAfterGuardBranch,
    fullImageGcFinishConsAfterCmp,
    nativeCons_guardSkip_memory,nativeCons_heapBranch_memory,
    nativeCons_heapCmp_memory,nativeCons_guardSkip_memory,
    nativeCons_guardBranch_memory,nativeCons_cmp_memory]
  simp [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]

private theorem fullImageGcFinishConsAfterHeapSkip_segments
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).segments =
      (gcFinish2 machine).segments := by
  rw [fullImageGcFinishConsAfterHeapSkip,
    fullImageGcFinishConsAfterHeapBranch,
    fullImageGcFinishConsAfterHeapCmp,
    fullImageGcFinishConsAfterGuardSkip,
    fullImageGcFinishConsAfterGuardBranch,
    fullImageGcFinishConsAfterCmp,
    nativeCons_guardSkip_segments,nativeCons_heapBranch_segments,
    nativeCons_heapCmp_segments,nativeCons_guardSkip_segments,
    nativeCons_guardBranch_segments,nativeCons_cmp_segments]
  simp [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]

/-- Data-only Cons layout for compiler-native execution.  Unlike the legacy
`ConsLayout`, it imposes no boot-code segment equation; the native decoder
route proves instruction availability separately. -/
structure FullImageConsDataLayout (st : State) : Prop where
  ds : st.segments .ds = 0x7c0
  bx : st.regs .bx = 2
  heapLower : 32768 ≤ (st.regs .cx).toNat
  heapUpper : (st.regs .cx).toNat + 4 < 65536

theorem FullImageConsDataLayout.ofStaged
    {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next)
    (bx : st.regs .bx = 2) (room : next + 1 < 8192) :
    FullImageConsDataLayout st := by
  have frontier : (st.regs .cx).toNat = 32768 + 4*next := by
    rw [heap.frontier,encodeCell_toNat heap.capacity]
  exact ⟨heap.ds,bx,by omega,by omega⟩

theorem FullImageConsDataLayout.addresses {st : State}
    (layout : FullImageConsDataLayout st) :
    (consFirst st).toNat = 31744+(st.regs .cx).toNat ∧
    (consSecond st).toNat = 31744+(st.regs .cx).toNat+2 := by
  constructor
  · unfold consFirst
    rw [layout.ds,physical_boot_toNat]
  · unfold consSecond
    rw [layout.ds,layout.bx,physical_boot_toNat]
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 from by decide]
    have := layout.heapUpper
    omega

theorem FullImageConsDataLayout.fieldsApart {st : State}
    (layout : FullImageConsDataLayout st) :
    WordApart (consFirst st) (consSecond st) := by
  obtain ⟨first,second⟩ := layout.addresses
  apply wordApart_of_lt
  · rw [first]
    omega
  · rw [second]
    omega
  · rw [first,second]
    omega

theorem fullImageCons_machineCell {st : State}
    (layout : FullImageConsDataLayout st) :
    MachineCell (cons6 st) (st.regs .cx) (st.regs .di) (st.regs .ax) := by
  have apart := layout.fieldsApart
  change read16 (cons6 st).memory
      (physical (st.segments .ds) (st.regs .cx)) = st.regs .di ∧
    read16 (cons6 st).memory
      (physical (st.segments .ds) (st.regs .cx+2)) = st.regs .ax
  change read16 (cons5 st).memory (consFirst st) = st.regs .di ∧
    read16 (cons5 st).memory (physical (st.segments .ds) (st.regs .cx+2)) = st.regs .ax
  have second : physical (st.segments .ds) (st.regs .cx+2) = consSecond st := by
    simp [consSecond,layout.bx,BitVec.add_comm]
  rw [second]
  rw [cons5_memory,cons3_memory]
  constructor
  · rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,
      write16_at]
  · rw [write16_at]

theorem fullImageCons_oldField {st : State}
    (layout : FullImageConsDataLayout st) {a next : Nat}
    (frontier : st.regs .cx = encodeCell next) (capacity : next < 8192)
    (old : a < next) (d : Nat) (field : d ≤ 2) :
    loadWord (cons6 st) .ds (encodeCell a+BitVec.ofNat 16 d) =
      loadWord st .ds (encodeCell a+BitVec.ofNat 16 d) := by
  obtain ⟨first,second⟩ := layout.addresses
  have nextNat : (st.regs .cx).toNat = 32768+4*next := by
    rw [frontier,encodeCell_toNat capacity]
  let p := physical (st.segments .ds) (encodeCell a+BitVec.ofNat 16 d)
  have point : p.toNat = 64512+4*a+d := by
    dsimp [p]
    rw [layout.ds,cellField_toNat (by omega) d field]
  have pointBound : p.toNat+1 < 1048576 := by rw [point]; omega
  have firstApart : WordApart p (consFirst st) :=
    wordApart_of_lt pointBound (by rw [first]; omega) (by
      rw [point,first,nextNat]
      omega)
  have secondApart : WordApart p (consSecond st) :=
    wordApart_of_lt pointBound (by rw [second]; omega) (by
      rw [point,second,nextNat]
      omega)
  change read16 (cons5 st).memory p = read16 st.memory p
  rw [cons5_memory,cons3_memory,
    read16_frame secondApart.1 secondApart.2.1 secondApart.2.2.1
      secondApart.2.2.2,
    read16_frame firstApart.1 firstApart.2.1 firstApart.2.2.1
      firstApart.2.2.2]

theorem fullImageCons_stagedHeap
    {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next)
    (layout : FullImageConsDataLayout st) (room : next+1 < 8192)
    {p q : Ptr}
    (car : st.regs .di = encodeGcPtr mark base p)
    (cdr : st.regs .ax = encodeGcPtr mark base q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q)
    (ap : C.Allowed mark base next p) (aq : C.Allowed mark base next q) :
    StagedHeap (cons6 st) (write h next (p,q)) mark base (next+1) := by
  refine ⟨heap.order,by have := heap.lower; omega,heap.ds,room,?_,?_,?_,?_,?_,?_⟩
  · rw [cons6_regs,heap.frontier,encodeCell_succ]
  · intro a u v hc
    by_cases same : a = next
    · omega
    · simp only [write,if_neg same] at hc
      have := heap.domain a u v hc
      omega
  · intro a u v hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      exact ⟨ptrInHeap_mono (by omega) hp,ptrInHeap_mono (by omega) hq⟩
    · simp only [write,if_neg same] at hc
      have children := heap.children a u v hc
      exact ⟨ptrInHeap_mono (by omega) children.1,
        ptrInHeap_mono (by omega) children.2⟩
  · intro a u v old hc
    have ne : a ≠ next := by have := heap.lower; omega
    exact heap.sourceChildren a u v old (by simpa [write,ne] using hc)
  · intro a u v lower hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      exact ⟨C.allowed_mono (by omega) ap,C.allowed_mono (by omega) aq⟩
    · simp only [write,if_neg same] at hc
      have children := heap.scratchChildren a u v lower hc
      exact ⟨C.allowed_mono (by omega) children.1,
        C.allowed_mono (by omega) children.2⟩
  · intro a u v hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      have lower : ¬ next < base := by have := heap.lower; omega
      simp only [if_neg lower]
      have fields := fullImageCons_machineCell layout
      rw [heap.frontier,car,cdr] at fields
      exact fields
    · simp only [write,if_neg same] at hc
      have old := heap.domain a u v hc
      have carFrame := fullImageCons_oldField layout heap.frontier heap.capacity
        old 0 (by decide)
      have cdrFrame := fullImageCons_oldField layout heap.frontier heap.capacity
        old 2 (by decide)
      have fields := heap.encoded a u v hc
      change (if a < base then
        loadWord (cons6 st) .ds (encodeCell a) = encodePtr u ∧
        loadWord (cons6 st) .ds (encodeCell a+2) = encodePtr v
      else loadWord (cons6 st) .ds (encodeCell a) = encodeGcPtr mark base u ∧
        loadWord (cons6 st) .ds (encodeCell a+2) = encodeGcPtr mark base v)
      have carFrame' : loadWord (cons6 st) .ds (encodeCell a) =
          loadWord st .ds (encodeCell a) := by simpa using carFrame
      have cdrFrame' : loadWord (cons6 st) .ds (encodeCell a+2) =
          loadWord st .ds (encodeCell a+2) := cdrFrame
      rw [carFrame',cdrFrame']
      exact fields

private theorem fullImageGcFinishConsAfterGuardSkip_registers
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterGuardSkip machine target).regs =
      (gcFinish2 machine).regs := by
  rw [fullImageGcFinishConsAfterGuardSkip,
    fullImageGcFinishConsAfterGuardBranch,fullImageGcFinishConsAfterCmp,
    nativeCons_guardSkip_registers,nativeCons_guardBranch_registers,
    nativeCons_cmp_registers]
  simp [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]

/-- The three resource facts which are intentionally absent from the generic
recursive post.  They are sufficient to decide both native Cons guards; no
successful continuation trace is stored here. -/
structure FullImageGcFinishResources (image : Image) (machine : State)
    (next : Nat) : Prop where
  dataBytes : DataBytesLoaded image machine
  stackFloor : 16416 ≤ (machine.regs .sp).toNat
  heapRoom : next + 1 < 8192

/-- The induction-owned facts which make a returned recursive child eligible
for the concrete Cons finish.  `DataBytesLoaded` cannot be recovered from the
current `FullImageGcRecursivePost`, so it remains an explicit preservation
obligation; the stronger child floor is converted to the post-return floor by
the proved two-byte stack restoration. -/
structure FullImageGcRecursiveFinishOwner (image : Image) (child afterCdr : State)
    (next : Nat) : Prop where
  dataBytes : DataBytesLoaded image afterCdr
  childStackFloor : 16416 ≤ (child.regs .sp).toNat
  heapRoom : next + 1 < 8192

theorem FullImageGcRecursiveFinishOwner.toFinishResources
    {image : Image} {afterCar child afterCdr : State}
    {src heap outHeap : Heap} {mark base next outNext cdrSteps : Nat}
    {carRoot cdr cdrRoot : Ptr}
    (owner : FullImageGcRecursiveFinishOwner image child afterCdr outNext)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot) :
    FullImageGcFinishResources image afterCdr outNext := by
  refine ⟨owner.dataBytes,?_,owner.heapRoom⟩
  rw [cdrPost.sp]
  change 16416 ≤ ((child.regs .sp).toNat + 2) % 65536
  have noWrap : (child.regs .sp).toNat + 2 < 65536 := by
    have := transport.savedCarUpper
    omega
  rw [Nat.mod_eq_of_lt noWrap]
  have := owner.childStackFloor
  omega

/-- The strengthened recursive implementation post owns exactly the three
facts required by the concrete post-cdr finish.  This projection is the
consumer-side reason for extending `FullImageGcMachineRefines`; no data-image
or stack/heap bound is reconstructed from the old postcondition. -/
theorem FullImageGcRecursiveOwnedPost.toFinishOwner
    {image : Image} {child afterCdr : State} {outHeap : Heap}
    {mark base next outNext steps : Nat} {cdrRoot : Ptr}
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr outHeap mark
      base next outNext steps cdrRoot) :
    FullImageGcRecursiveFinishOwner image child afterCdr outNext :=
  ⟨owned.dataBytes,owned.entryStackFloor,owned.heapRoom⟩

private theorem FullImageGcRecursivePost.runtimePatches_afterHeapSkip
    {text : String} {image : Image} {afterCar child afterCdr : State}
    {src heap outHeap : Heap} {mark base next outNext cdrSteps : Nat}
    {carRoot cdr cdrRoot : Ptr} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot) :
    RuntimePatchesLoaded image
      (fullImageGcFinishConsAfterHeapSkip afterCdr target) := by
  have entry : afterCdr.ip = BitVec.ofNat 16 320 :=
    cdrPost.returned.trans transport.entry.returnAddress
  have ss : afterCdr.segments .ss = (0x7c0 : Word) := by
    rw [cdrPost.segments]
    exact transport.entry.stackSegment
  have stackUpper : (afterCdr.regs .sp).toNat+1 < 32768 := by
    rw [cdrPost.sp]
    simp only [BitVec.toNat_add]
    change (((child.regs .sp).toNat+2)%65536)+1 < 32768
    have childBound := (child.regs .sp).isLt
    have savedUpper := transport.savedCarUpper
    rw [Nat.mod_eq_of_lt (by omega : (child.regs .sp).toNat+2 < 65536)]
    omega
  have runtimeFinish : RuntimePatchesLoaded image (gcFinish2 afterCdr) := by
    intro offset byte member
    rw [gc_finish_call_memory afterCdr entry]
    exact (cdrPost.runtimeWrites.fullImage_stack_store compiled ss stackUpper)
      offset byte member
  intro offset byte member
  rw [fullImageGcFinishConsAfterHeapSkip_memory]
  exact runtimeFinish offset byte member

private theorem fullImageGcFinish_stackBoundaryWord {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : DataBytesLoaded image machine)
    (ds : machine.segments .ds = BitVec.ofNat 16 image.layout.segment) :
    loadWord machine .ds (BitVec.ofNat 16 0xfffc) =
      BitVec.ofNat 16 16416 := by
  have members := fullCompile_stackBoundary_bytes compiled
  have low := loaded 65532 (BitVec.ofNat 8 0x20) members.1
  have high := loaded 65533 (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65532) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65533) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [ds,segment,nextAddress,low,high]
  rfl

private theorem fullImageGcFinish_heapBoundaryWord {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : DataBytesLoaded image machine)
    (ds : machine.segments .ds = BitVec.ofNat 16 image.layout.segment) :
    loadWord machine .ds (BitVec.ofNat 16 0xfffe) =
      BitVec.ofNat 16 65528 := by
  have members := fullCompile_heapBoundary_bytes compiled
  have low := loaded 65534 (BitVec.ofNat 8 0xf8) members.1
  have high := loaded 65535 (BitVec.ofNat 8 0xff) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress :
      physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65534) + 1 =
        physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65535) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_next_toNat]
    · rw [bootData_physical (by omega),bootData_physical (by omega)]
      simp
    · rw [bootData_physical (by omega)]
      simp
  rw [segment] at low high
  simp only [loadWord,read16]
  rw [ds,segment,nextAddress,low,high]
  rfl

/-- The actual post-cdr state takes POP/CALL to patched raw240, follows the
compiler-resolved label-6 jump, and decodes the first native Cons guard CMP.
This is the maximal unconditional bodyPrefix: choosing the following guard and
allocation branches additionally needs the full-image boundary words,
reserve floor, and one-cell heap headroom. -/
theorem FullImageGcRecursivePost.actualFinishPatchCmp {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 4 afterCdr
        (RuntimeCore.execute false nativeConsCmpInstruction 4
          (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target)) := by
  have finish := cdrPost.actualFinishEntry compiled transport
  have entry : afterCdr.ip = BitVec.ofNat 16 320 :=
    cdrPost.returned.trans transport.entry.returnAddress
  have ss : afterCdr.segments .ss = (0x7c0 : Word) := by
    rw [cdrPost.segments]
    exact transport.entry.stackSegment
  have stackUpper : (afterCdr.regs .sp).toNat+1 < 32768 := by
    rw [cdrPost.sp]
    simp only [BitVec.toNat_add]
    change (((child.regs .sp).toNat+2)%65536)+1 < 32768
    have childBound := (child.regs .sp).isLt
    have savedUpper := transport.savedCarUpper
    rw [Nat.mod_eq_of_lt (by omega : (child.regs .sp).toNat+2 < 65536)]
    omega
  have runtimeFinish : RuntimePatchesLoaded image (gcFinish2 afterCdr) := by
    intro offset byte member
    rw [gc_finish_call_memory afterCdr entry]
    exact (cdrPost.runtimeWrites.fullImage_stack_store compiled ss stackUpper)
      offset byte member
  have codeFinish : CodeBytesLoaded image (gcFinish2 afterCdr) := by
    intro i byte selected
    rw [gc_finish_call_memory afterCdr entry]
    exact (cdrPost.nativeCode.fullImage_stack_store compiled ss stackUpper)
      i byte selected
  have csAfter : afterCdr.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [cdrPost.segments]
    exact transport.entry.codeSegment
  have csFinish : (gcFinish2 afterCdr).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,setIp,storeWord,
      setMemory,readOperand] using csAfter
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 240) (length := 6) (label := 6) built (by simp)
  have patchStep : ArchitectureCore.Step (gcFinish2 afterCdr)
      (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target) := by
    apply patchedRuntime_selectedPatch_step
      (offset := 240) (length := 6) (label := 6) (target := target)
      (shape := fullCompile_runtimeBuiltShape compiled)
      (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
      (loaded := runtimeFinish) (cs := csFinish) (ip := finish.2)
      (found := found) (lengthBound := by decide)
      (runtimeBound := by decide)
    intro runtime index built indexBound
    exact buildRuntime_consPatch_getElem? found built (by omega)
  have patchIp :
      (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target).ip =
        BitVec.ofNat 16 target := by
    exact resolvedRuntimePatch_execute_ip (gcFinish2 afterCdr) 240 target
      (by decide) finish.2
  have codePatch : CodeBytesLoaded image
      (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target) := by
    simpa [CodeBytesLoaded,fullImageGcFinishConsPatchAfter,
      RuntimeCore.execute,setIp] using codeFinish
  have csPatch :
      (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    simpa [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp] using
      csFinish
  obtain ⟨nativeTarget,nativeFound,baseBound,guard⟩ :=
    fullCompile_nativeConsCode compiled
  have same : nativeTarget = target := by
    rw [found] at nativeFound
    exact (Except.ok.inj nativeFound).symm
  subst nativeTarget
  have cmpStep : ArchitectureCore.Step
      (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target)
      (RuntimeCore.execute false nativeConsCmpInstruction 4
        (fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target)) := by
    exact nativeCons_label6_cmp_step
      (nativeConsGuardLoaded_of_code found baseBound guard codePatch)
      csPatch patchIp
  refine ⟨target,found,?_⟩
  exact architectureSteps_append_finish finish.1
    (.succ patchStep (.succ cmpStep (.zero _)))

/-- With the missing loaded-data and stack-floor facts made explicit, the
arbitrary post-cdr continuation decides the compiled stack guard and executes
the following heap-limit comparison.  All seven transitions are decoded
architectural steps; no previous successful execution is assumed. -/
theorem FullImageGcRecursivePost.actualFinishToHeapCmp {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 7 afterCdr
        (fullImageGcFinishConsAfterHeapCmp afterCdr target) ∧
      (fullImageGcFinishConsAfterHeapCmp afterCdr target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+4) ∧
      DataBytesLoaded image
        (fullImageGcFinishConsAfterHeapCmp afterCdr target) ∧
      CodeBytesLoaded image
        (fullImageGcFinishConsAfterHeapCmp afterCdr target) ∧
      (fullImageGcFinishConsAfterHeapCmp afterCdr target).segments .cs =
        BitVec.ofNat 16 image.executionSegment ∧
      (fullImageGcFinishConsAfterHeapCmp afterCdr target).segments .ds =
        BitVec.ofNat 16 image.layout.segment ∧
      (fullImageGcFinishConsAfterHeapCmp afterCdr target).regs .cx =
        encodeCell outNext := by
  obtain ⟨target,found,prefixSteps⟩ :=
    cdrPost.actualFinishPatchCmp compiled transport
  let patched := fullImageGcFinishConsPatchAfter (gcFinish2 afterCdr) target
  let afterCmp := fullImageGcFinishConsAfterCmp afterCdr target
  let afterBranch := fullImageGcFinishConsAfterGuardBranch afterCdr target
  let afterSkip := fullImageGcFinishConsAfterGuardSkip afterCdr target
  let afterHeapCmp := fullImageGcFinishConsAfterHeapCmp afterCdr target
  let afterHeapBranch := fullImageGcFinishConsAfterHeapBranch afterCdr target
  let afterHeapSkip := fullImageGcFinishConsAfterHeapSkip afterCdr target
  have entry : afterCdr.ip = BitVec.ofNat 16 320 :=
    cdrPost.returned.trans transport.entry.returnAddress
  have ss : afterCdr.segments .ss = (0x7c0 : Word) := by
    rw [cdrPost.segments]
    exact transport.entry.stackSegment
  have ds : afterCdr.segments .ds = (0x7c0 : Word) := by
    rw [cdrPost.segments]
    exact transport.entry.dataSegment
  have stackUpper : (afterCdr.regs .sp).toNat+1 < 32768 := by
    rw [cdrPost.sp]
    simp only [BitVec.toNat_add]
    change (((child.regs .sp).toNat+2)%65536)+1 < 32768
    have childBound := (child.regs .sp).isLt
    have savedUpper := transport.savedCarUpper
    rw [Nat.mod_eq_of_lt (by omega : (child.regs .sp).toNat+2 < 65536)]
    omega
  have stackLayout : FullImageDataStackWordLayout afterCdr
      (afterCdr.regs .sp) :=
    ⟨ds,ss,by have := resources.stackFloor; omega,stackUpper⟩
  have framedData := resources.dataBytes.fullImage_stack_store compiled
    (value := BitVec.ofNat 16 324) stackLayout
    (by have := resources.stackFloor; omega)
  have dataFinish : DataBytesLoaded image (gcFinish2 afterCdr) := by
    intro i byte member
    rw [gc_finish_call_memory afterCdr entry]
    simpa [storeWord,setMemory] using framedData i byte member
  have dataPatched : DataBytesLoaded image patched := by
    simpa [DataBytesLoaded,patched,fullImageGcFinishConsPatchAfter,
      RuntimeCore.execute,setIp] using dataFinish
  have codeFinish : CodeBytesLoaded image (gcFinish2 afterCdr) := by
    intro i byte selected
    rw [gc_finish_call_memory afterCdr entry]
    exact (cdrPost.nativeCode.fullImage_stack_store compiled ss stackUpper)
      i byte selected
  have codePatched : CodeBytesLoaded image patched := by
    simpa [CodeBytesLoaded,patched,fullImageGcFinishConsPatchAfter,
      RuntimeCore.execute,setIp] using codeFinish
  have csAfter : afterCdr.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [cdrPost.segments]
    exact transport.entry.codeSegment
  have csPatched : patched.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [patched,fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp,
      gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,storeWord,setMemory,
      readOperand] using csAfter
  have patchIp : patched.ip = BitVec.ofNat 16 target := by
    have finish := cdrPost.actualFinishEntry compiled transport
    exact resolvedRuntimePatch_execute_ip (gcFinish2 afterCdr) 240 target
      (by decide) finish.2
  obtain ⟨guardTarget,guardFound,guardBound,guardCode⟩ :=
    fullCompile_nativeConsGuardBranchCode compiled
  have guardSame : guardTarget = target := by
    rw [found] at guardFound
    exact (Except.ok.inj guardFound).symm
  subst guardTarget
  obtain ⟨skipTarget,skipFound,skipBound,skipCode⟩ :=
    fullCompile_nativeConsGuardSkipCode compiled
  have skipSame : skipTarget = target := by
    rw [found] at skipFound
    exact (Except.ok.inj skipFound).symm
  subst skipTarget
  obtain ⟨heapTarget,overflowTarget,heapFound,overflowFound,heapBound,heapCode⟩ :=
    fullCompile_nativeConsHeapBranchCode compiled
  have heapSame : heapTarget = target := by
    rw [found] at heapFound
    exact (Except.ok.inj heapFound).symm
  subst heapTarget
  have codeCmp : CodeBytesLoaded image afterCmp := by
    simpa [CodeBytesLoaded,afterCmp,fullImageGcFinishConsAfterCmp,
      nativeCons_cmp_memory] using codePatched
  have csCmp : afterCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [afterCmp,fullImageGcFinishConsAfterCmp,nativeCons_cmp_segments]
      using csPatched
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+4) := by
    change patched.ip + BitVec.ofNat 16 4 = _
    rw [patchIp,BitVec.ofNat_add_ofNat]
  have patchDs : patched.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
    rw [segment]
    simpa [patched,fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp,
      gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,storeWord,setMemory,
      readOperand] using ds
  have stackBoundary := fullImageGcFinish_stackBoundaryWord compiled
    dataPatched patchDs
  have patchSp : patched.regs .sp = afterCdr.regs .sp := by
    simpa [patched,fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]
      using gc_finish_entry_regs afterCdr .sp
  have guardCarry : afterCmp.flags.carry = false := by
    change decide ((patched.regs .sp).toNat <
      (loadWord patched .ds (BitVec.ofNat 16 0xfffc)).toNat) = false
    rw [stackBoundary,patchSp]
    have floor := resources.stackFloor
    simp [show ¬ (afterCdr.regs .sp).toNat < 16416 by omega]
  have guardLoaded := nativeConsGuardBranchLoaded_of_code
    guardBound guardCode codeCmp
  have guardStep : ArchitectureCore.Step afterCmp afterBranch := by
    exact nativeCons_label6_guardBranch_step guardLoaded csCmp ipCmp
  have ipBranch : afterBranch.ip = BitVec.ofNat 16 (target+6) := by
    exact nativeCons_guardBranch_ip_of_not_carry ipCmp guardCarry
  have codeBranch : CodeBytesLoaded image afterBranch := by
    intro i byte selected
    rw [show afterBranch.memory = afterCmp.memory by
      exact nativeCons_guardBranch_memory afterCmp]
    exact codeCmp i byte selected
  have csBranch : afterBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [show afterBranch.segments = afterCmp.segments by
      exact nativeCons_guardBranch_segments afterCmp]
    exact csCmp
  have guardSkipLoaded := nativeConsGuardSkipLoaded_of_code
    skipBound skipCode codeBranch
  have guardSkipStep : ArchitectureCore.Step afterBranch afterSkip :=
    nativeCons_guardSkip_step guardSkipLoaded csBranch ipBranch
  have ipSkip : afterSkip.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum) :=
    nativeCons_guardSkip_ip ipBranch
  have codeSkip : CodeBytesLoaded image afterSkip := by
    intro i byte selected
    rw [show afterSkip.memory = afterBranch.memory by
      exact nativeCons_guardSkip_memory afterBranch]
    exact codeBranch i byte selected
  have csSkip : afterSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [show afterSkip.segments = afterBranch.segments by
      exact nativeCons_guardSkip_segments afterBranch]
    exact csBranch
  have heapCmpCode : (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,
        BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff] := by
    have selected := congrArg (List.take 4) heapCode
    simpa [nativeConsHeapBranchBytes,List.take_take] using selected
  have heapCmpLoaded := nativeConsHeapCmpLoaded_of_code
    heapBound heapCmpCode codeSkip
  have heapCmpStep : ArchitectureCore.Step afterSkip afterHeapCmp :=
    nativeCons_label6_heapCmp_step heapCmpLoaded csSkip ipSkip
  have ipHeapCmp : afterHeapCmp.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+4) := by
    change (RuntimeCore.execute false nativeConsHeapCmpInstruction 4
      afterSkip).ip = _
    rw [nativeCons_heapCmp_ip,ipSkip]
    simp [BitVec.ofNat_add_ofNat]
  have dataCmp : DataBytesLoaded image afterCmp := by
    simpa [DataBytesLoaded,afterCmp,fullImageGcFinishConsAfterCmp,
      nativeCons_cmp_memory] using dataPatched
  have dataBranch : DataBytesLoaded image afterBranch := by
    intro i byte selected
    rw [show afterBranch.memory = afterCmp.memory by
      exact nativeCons_guardBranch_memory afterCmp]
    exact dataCmp i byte selected
  have dataSkip : DataBytesLoaded image afterSkip := by
    intro i byte selected
    rw [show afterSkip.memory = afterBranch.memory by
      exact nativeCons_guardSkip_memory afterBranch]
    exact dataBranch i byte selected
  have dataHeapCmp : DataBytesLoaded image afterHeapCmp := by
    intro i byte selected
    rw [show afterHeapCmp.memory = afterSkip.memory by
      exact nativeCons_heapCmp_memory afterSkip]
    exact dataSkip i byte selected
  have codeHeapCmp : CodeBytesLoaded image afterHeapCmp := by
    intro i byte selected
    rw [show afterHeapCmp.memory = afterSkip.memory by
      exact nativeCons_heapCmp_memory afterSkip]
    exact codeSkip i byte selected
  have csHeapCmp : afterHeapCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [show afterHeapCmp.segments = afterSkip.segments by
      exact nativeCons_heapCmp_segments afterSkip]
    exact csSkip
  have dsHeapCmp : afterHeapCmp.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    rw [show afterHeapCmp.segments = afterSkip.segments by
      exact nativeCons_heapCmp_segments afterSkip]
    rw [show afterSkip.segments = afterBranch.segments by
      exact nativeCons_guardSkip_segments afterBranch]
    rw [show afterBranch.segments = afterCmp.segments by
      exact nativeCons_guardBranch_segments afterCmp]
    rw [show afterCmp.segments = patched.segments by
      exact nativeCons_cmp_segments patched]
    exact patchDs
  have cxHeapCmp : afterHeapCmp.regs .cx = encodeCell outNext := by
    rw [show afterHeapCmp.regs = afterSkip.regs by
      exact nativeCons_heapCmp_registers afterSkip]
    rw [fullImageGcFinishConsAfterGuardSkip_registers]
    rw [gc_finish_entry_regs]
    exact cdrPost.staged.frontier
  refine ⟨target,found,?_,ipHeapCmp,dataHeapCmp,codeHeapCmp,csHeapCmp,
    dsHeapCmp,cxHeapCmp⟩
  exact architectureSteps_append_finish prefixSteps
    (.succ guardStep (.succ guardSkipStep (.succ heapCmpStep (.zero _))))

private theorem encodeCell_heapBoundary_le {next : Nat}
    (room : next + 1 < 8192) :
    (encodeCell next).toNat ≤ 65528 := by
  rw [encodeCell_toNat (by omega)]
  omega

private theorem nativeCons_heapCmp_notAbove_of_result_le (machine : State)
    (bound :
      ((RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).regs
          .cx).toNat ≤
        (loadWord
          (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine)
          .ds (BitVec.ofNat 16 0xfffe)).toNat) :
    (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).flags.carry =
        true ∨
      (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).flags.zero =
        true := by
  have beforeBound : (machine.regs .cx).toNat ≤
      (loadWord machine .ds (BitVec.ofNat 16 0xfffe)).toNat := by
    rw [nativeCons_heapCmp_registers] at bound
    change (machine.regs .cx).toNat ≤
      (read16
        (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).memory
        (physical
          ((RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).segments .ds)
          (BitVec.ofNat 16 0xfffe))).toNat at bound
    rw [
      show (RuntimeCore.execute false nativeConsHeapCmpInstruction 4
        machine).memory = machine.memory from nativeCons_heapCmp_memory machine,
      show (RuntimeCore.execute false nativeConsHeapCmpInstruction 4
        machine).segments = machine.segments from
          nativeCons_heapCmp_segments machine] at bound
    exact bound
  by_cases less : (machine.regs .cx).toNat <
      (loadWord machine .ds (BitVec.ofNat 16 0xfffe)).toNat
  · exact Or.inl ((nativeCons_heapCmp_carry machine).2 less)
  · right
    have sameNat : (machine.regs .cx).toNat =
        (loadWord machine .ds (BitVec.ofNat 16 0xfffe)).toNat := by omega
    have same : machine.regs .cx =
        loadWord machine .ds (BitVec.ofNat 16 0xfffe) :=
      BitVec.eq_of_toNat_eq sameNat
    change (aluFlags .cmp (machine.regs .cx)
      (loadWord machine .ds (BitVec.ofNat 16 0xfffe)) machine.flags).zero = true
    rw [same]
    simp [aluFlags,aluResult]

/-- The full heap guard accepts the exact last safe frontier as well as every
smaller one: the compiled branch is unsigned `JA`, so equality is witnessed by
ZF rather than incorrectly requiring CF.  The actual branch and trampoline
therefore extend the arbitrary post-cdr trace to the first allocation opcode. -/
theorem FullImageGcRecursivePost.actualFinishToAllocation {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 9 afterCdr
        (fullImageGcFinishConsAfterHeapSkip afterCdr target) ∧
      (fullImageGcFinishConsAfterHeapSkip afterCdr target).ip =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12) := by
  obtain ⟨target,found,prefixTrace,ipHeapCmp,dataHeapCmp,codeHeapCmp,csHeapCmp,
    dsHeapCmp,cxHeapCmp⟩ :=
    cdrPost.actualFinishToHeapCmp compiled transport resources
  let afterHeapCmp := fullImageGcFinishConsAfterHeapCmp afterCdr target
  let afterHeapBranch := fullImageGcFinishConsAfterHeapBranch afterCdr target
  let afterHeapSkip := fullImageGcFinishConsAfterHeapSkip afterCdr target
  obtain ⟨heapTarget,overflowTarget,heapFound,overflowFound,heapBound,heapCode⟩ :=
    fullCompile_nativeConsHeapBranchCode compiled
  have heapSame : heapTarget = target := by
    rw [found] at heapFound
    exact (Except.ok.inj heapFound).symm
  subst heapTarget
  have heapBoundary := fullImageGcFinish_heapBoundaryWord compiled
    dataHeapCmp dsHeapCmp
  have frontierLe : (afterHeapCmp.regs .cx).toNat ≤ 65528 := by
    rw [cxHeapCmp]
    exact encodeCell_heapBoundary_le resources.heapRoom
  have guard : afterHeapCmp.flags.carry = true ∨
      afterHeapCmp.flags.zero = true := by
    apply nativeCons_heapCmp_notAbove_of_result_le
      (machine := fullImageGcFinishConsAfterGuardSkip afterCdr target)
    have resultLe :
        ((fullImageGcFinishConsAfterHeapCmp afterCdr target).regs .cx).toNat ≤
          (loadWord (fullImageGcFinishConsAfterHeapCmp afterCdr target) .ds
            (BitVec.ofNat 16 0xfffe)).toNat := by
      rw [heapBoundary]
      simp only [BitVec.toNat_ofNat]
      simpa [afterHeapCmp] using frontierLe
    exact resultLe
  have branchLoaded := nativeConsHeapBranchLoaded_of_code
    heapBound heapCode codeHeapCmp
  have branchStep : ArchitectureCore.Step afterHeapCmp afterHeapBranch :=
    nativeCons_heapBranch_step branchLoaded csHeapCmp ipHeapCmp
  have ipBranch : afterHeapBranch.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+6) := by
    change (RuntimeCore.execute false nativeConsHeapBranchInstruction 2
      (fullImageGcFinishConsAfterHeapCmp afterCdr target)).ip = _
    rw [nativeCons_heapBranch_ip]
    rcases guard with carry | zero
    · rw [carry]
      simp [ipHeapCmp,BitVec.ofNat_add_ofNat]
    · rw [zero]
      simp [ipHeapCmp,BitVec.ofNat_add_ofNat]
  have skipLoaded : NativeConsHeapSkipLoaded image afterHeapBranch target := by
    intro i byte selected
    rw [show afterHeapBranch.memory = afterHeapCmp.memory by
      exact nativeCons_heapBranch_memory afterHeapCmp]
    exact (nativeConsHeapSkipLoaded_of_branch branchLoaded) i byte selected
  have csBranch : afterHeapBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [show afterHeapBranch.segments = afterHeapCmp.segments by
      exact nativeCons_heapBranch_segments afterHeapCmp]
    exact csHeapCmp
  have skipStep : ArchitectureCore.Step afterHeapBranch afterHeapSkip :=
    nativeCons_heapSkip_step skipLoaded csBranch ipBranch
  have ipSkip : afterHeapSkip.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+12) :=
    nativeCons_heapSkip_ip ipBranch
  refine ⟨target,found,?_,ipSkip⟩
  exact architectureSteps_append_finish prefixTrace
    (.succ branchStep (.succ skipStep (.zero _)))

def fullImageGcFinishConsAfterAllocationXchg (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false nativeConsAllocationXchgInstruction 2
    (fullImageGcFinishConsAfterHeapSkip machine target)

def fullImageGcFinishConsAfterAllocationFirstStore (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
    (fullImageGcFinishConsAfterAllocationXchg machine target)

def fullImageGcFinishConsAfterAllocationSecondStore (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
    (fullImageGcFinishConsAfterAllocationFirstStore machine target)

def fullImageGcFinishConsAfterAllocationJump (machine : State)
    (target : Nat) : State :=
  RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
    (fullImageGcFinishConsAfterAllocationSecondStore machine target)

/-- The resource-qualified arbitrary post-cdr route continues through the
actual allocation bodyPrefix to raw246.  Both data stores are separately framed
against the native allocation bytes; no store-preservation or successful
continuation history is assumed. -/
theorem FullImageGcRecursivePost.actualFinishToRuntimeTail {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 13 afterCdr
        (fullImageGcFinishConsAfterAllocationJump afterCdr target) ∧
      (fullImageGcFinishConsAfterAllocationJump afterCdr target).ip =
        BitVec.ofNat 16 246 ∧
      fullImageGcFinishConsAfterAllocationSecondStore afterCdr target =
        cons3 (fullImageGcFinishConsAfterHeapSkip afterCdr target) := by
  obtain ⟨target,found,prefixSteps,ipStart⟩ :=
    cdrPost.actualFinishToAllocation compiled transport resources
  obtain ⟨heapTarget,heapFound,_heapPrefix,_ipHeapCmp,_dataHeapCmp,
      codeHeapCmp,csHeapCmp,dsHeapCmp,_cxHeapCmp⟩ :=
    cdrPost.actualFinishToHeapCmp compiled transport resources
  have targetSame : heapTarget = target := by
    rw [found] at heapFound
    exact (Except.ok.inj heapFound).symm
  subst heapTarget
  let afterHeapCmp := fullImageGcFinishConsAfterHeapCmp afterCdr target
  let afterHeapBranch := fullImageGcFinishConsAfterHeapBranch afterCdr target
  let afterHeapSkip := fullImageGcFinishConsAfterHeapSkip afterCdr target
  let afterXchg := fullImageGcFinishConsAfterAllocationXchg afterCdr target
  let afterFirst :=
    fullImageGcFinishConsAfterAllocationFirstStore afterCdr target
  let afterSecond :=
    fullImageGcFinishConsAfterAllocationSecondStore afterCdr target
  let afterJump := fullImageGcFinishConsAfterAllocationJump afterCdr target
  have codeBranch : CodeBytesLoaded image afterHeapBranch := by
    intro i byte selected
    rw [show afterHeapBranch.memory = afterHeapCmp.memory by
      exact nativeCons_heapBranch_memory afterHeapCmp]
    exact codeHeapCmp i byte selected
  have codeStart : CodeBytesLoaded image afterHeapSkip := by
    intro i byte selected
    rw [show afterHeapSkip.memory = afterHeapBranch.memory by
      exact nativeCons_guardSkip_memory afterHeapBranch]
    exact codeBranch i byte selected
  have csBranch : afterHeapBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [show afterHeapBranch.segments = afterHeapCmp.segments by
      exact nativeCons_heapBranch_segments afterHeapCmp]
    exact csHeapCmp
  have csStart : afterHeapSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [show afterHeapSkip.segments = afterHeapBranch.segments by
      exact nativeCons_guardSkip_segments afterHeapBranch]
    exact csBranch
  have dsBranch : afterHeapBranch.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    rw [show afterHeapBranch.segments = afterHeapCmp.segments by
      exact nativeCons_heapBranch_segments afterHeapCmp]
    exact dsHeapCmp
  have dsStart : afterHeapSkip.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    rw [show afterHeapSkip.segments = afterHeapBranch.segments by
      exact nativeCons_guardSkip_segments afterHeapBranch]
    exact dsBranch
  obtain ⟨allocationTarget,tailTarget,allocationFound,tailFound,baseBound,
      allocationCode⟩ := fullCompile_nativeConsAllocationCode compiled
  have allocationSame : allocationTarget = target := by
    rw [found] at allocationFound
    exact (Except.ok.inj allocationFound).symm
  subst allocationTarget
  have tailSame : tailTarget = 246 := by
    rw [fullCompile_rawLabel246 compiled] at tailFound
    exact (Except.ok.inj tailFound).symm
  subst tailTarget
  have certificate := fullCompile_loaderCertificate compiled
  have allocationLoaded : NativeConsAllocationLoaded image afterHeapSkip target :=
    nativeConsAllocationLoaded_of_code baseBound allocationCode codeStart
  have codeLength :
      ((image.code.drop ((target-image.layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+12)).take 9).length = 9 := by
    rw [allocationCode]
    simp [nativeConsAllocationBytes,relativeBytes,wordBytes]
  have routeBound :
      target+(Full.stackGuard.map Asm.size).sum+21 ≤ 65536 := by
    have fullBound := certificate.addresses.codeBound
    have sliceBound :
        (target-image.layout.codeStart)+
          (Full.stackGuard.map Asm.size).sum+12+9 ≤ image.code.length := by
      simp only [List.length_take,List.length_drop] at codeLength
      omega
    omega
  have xchgStep : ArchitectureCore.Step afterHeapSkip afterXchg := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2 _)
    exact nativeCons_allocationXchg_step allocationLoaded csStart ipStart
  have ipXchg : afterXchg.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+14) := by
    simp only [afterXchg,fullImageGcFinishConsAfterAllocationXchg,
      nativeCons_allocationXchg_ip]
    rw [ipStart]
    simp [BitVec.ofNat_add_ofNat]
  have loadedXchg : NativeConsAllocationLoaded image afterXchg target :=
    allocationLoaded.memory_frame (nativeCons_allocationXchg_memory _)
  have csXchg : afterXchg.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa only [afterXchg,fullImageGcFinishConsAfterAllocationXchg,
      nativeCons_allocationXchg_segments] using csStart
  have dsXchg : afterXchg.segments .ds = BitVec.ofNat 16 0x07c0 := by
    rw [certificate.addresses.dataSegment] at dsStart
    simpa only [afterXchg,fullImageGcFinishConsAfterAllocationXchg,
      nativeCons_allocationXchg_segments] using dsStart
  have firstStoreStep : ArchitectureCore.Step afterXchg afterFirst := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2 _)
    exact nativeCons_allocationFirstStore_step loadedXchg csXchg ipXchg
  have ipFirst : afterFirst.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+16) := by
    simp only [afterFirst,fullImageGcFinishConsAfterAllocationFirstStore,
      nativeCons_allocationFirstStore_ip]
    rw [ipXchg]
    simp [BitVec.ofNat_add_ofNat]
  have loadedFirst : NativeConsAllocationLoaded image afterFirst target :=
    loadedXchg.data_word_frame certificate.addresses.executionSegment dsXchg
      routeBound (nativeCons_allocationFirstStore_memory _)
  have csFirst : afterFirst.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa only [afterFirst,fullImageGcFinishConsAfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments] using csXchg
  have dsFirst : afterFirst.segments .ds = BitVec.ofNat 16 0x07c0 := by
    simpa only [afterFirst,fullImageGcFinishConsAfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments] using dsXchg
  have secondStoreStep : ArchitectureCore.Step afterFirst afterSecond := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2 _)
    exact nativeCons_allocationSecondStore_step loadedFirst csFirst ipFirst
  have ipSecond : afterSecond.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+18) := by
    simp only [afterSecond,fullImageGcFinishConsAfterAllocationSecondStore,
      nativeCons_allocationSecondStore_ip]
    rw [ipFirst]
    simp [BitVec.ofNat_add_ofNat]
  have loadedSecond : NativeConsAllocationLoaded image afterSecond target :=
    loadedFirst.data_word_frame certificate.addresses.executionSegment dsFirst
      routeBound (nativeCons_allocationSecondStore_memory _)
  have csSecond : afterSecond.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa only [afterSecond,fullImageGcFinishConsAfterAllocationSecondStore,
      nativeCons_allocationSecondStore_segments] using csFirst
  have jumpStep : ArchitectureCore.Step afterSecond afterJump := by
    change ArchitectureCore.Step _
      (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3 _)
    exact nativeCons_allocationJump_step loadedSecond csSecond ipSecond
  have ipJump : afterJump.ip = BitVec.ofNat 16 246 := by
    change (RuntimeCore.execute false
      (nativeConsAllocationJumpInstruction target) 3 afterSecond).ip = _
    exact nativeCons_allocationJump_ip routeBound ipSecond
  have semanticPrefix : afterSecond = cons3 afterHeapSkip :=
    nativeCons_allocationPrefix_eq_cons3 _
  have allocationSteps : ArchitectureCore.Steps 4 afterHeapSkip afterJump :=
    .succ xchgStep (.succ firstStoreStep
      (.succ secondStoreStep (.succ jumpStep (.zero _))))
  refine ⟨target,found,architectureSteps_append_finish prefixSteps allocationSteps,
    ipJump,semanticPrefix⟩

private theorem consTail_after_jumpRelative
    (machine : State) (displacement : Word) :
    consTail250After (consTail249After (consTail246After
      (RuntimeCore.execute false (.jumpRelative displacement) 3 machine))) =
    consTail250After (consTail249After (consTail246After machine)) := by
  rfl

/-- The arbitrary post-cdr route continues from the framed allocation stores
through the actual raw246/249/250 runtime tail.  Runtime-patch preservation is
rebuilt from the original recursive post and two explicit data-word frames;
the large full-image state is never unfolded to justify the tail bytes. -/
theorem FullImageGcRecursivePost.actualFinishToCons6 {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 16 afterCdr
        (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)) := by
  obtain ⟨target,found,prefixSteps,ipJump,semanticPrefix⟩ :=
    cdrPost.actualFinishToRuntimeTail compiled transport resources
  let afterHeapSkip := fullImageGcFinishConsAfterHeapSkip afterCdr target
  let afterXchg := fullImageGcFinishConsAfterAllocationXchg afterCdr target
  let afterFirst :=
    fullImageGcFinishConsAfterAllocationFirstStore afterCdr target
  let afterSecond :=
    fullImageGcFinishConsAfterAllocationSecondStore afterCdr target
  let afterJump := fullImageGcFinishConsAfterAllocationJump afterCdr target
  have patchesStart : RuntimePatchesLoaded image afterHeapSkip :=
    cdrPost.runtimePatches_afterHeapSkip compiled transport
  have patchesXchg : RuntimePatchesLoaded image afterXchg := by
    intro offset byte member
    rw [show afterXchg.memory = afterHeapSkip.memory by
      exact nativeCons_allocationXchg_memory afterHeapSkip]
    exact patchesStart offset byte member
  have dsStart : afterHeapSkip.segments .ds = BitVec.ofNat 16 0x07c0 := by
    have dsAfter : afterCdr.segments .ds = BitVec.ofNat 16 0x07c0 := by
      rw [cdrPost.segments]
      exact transport.entry.dataSegment
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).segments .ds = _
    rw [fullImageGcFinishConsAfterHeapSkip_segments]
    simpa [gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,setIp,storeWord,
      setMemory,readOperand] using dsAfter
  have dsXchg : afterXchg.segments .ds = BitVec.ofNat 16 0x07c0 := by
    simpa only [afterXchg,fullImageGcFinishConsAfterAllocationXchg,
      nativeCons_allocationXchg_segments] using dsStart
  have certificate := fullCompile_loaderCertificate compiled
  have patchesFirst : RuntimePatchesLoaded image afterFirst :=
    patchesXchg.data_word_frame certificate.addresses dsXchg
      (nativeCons_allocationFirstStore_memory _)
  have dsFirst : afterFirst.segments .ds = BitVec.ofNat 16 0x07c0 := by
    simpa only [afterFirst,fullImageGcFinishConsAfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments] using dsXchg
  have patchesSecond : RuntimePatchesLoaded image afterSecond :=
    patchesFirst.data_word_frame certificate.addresses dsFirst
      (nativeCons_allocationSecondStore_memory _)
  have patchesJump : RuntimePatchesLoaded image afterJump := by
    intro offset byte member
    rw [show afterJump.memory = afterSecond.memory by
      exact nativeCons_allocationJump_memory afterSecond target]
    exact patchesSecond offset byte member
  have csStart : afterHeapSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    have csAfter : afterCdr.segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [cdrPost.segments]
      exact transport.entry.codeSegment
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).segments .cs = _
    rw [fullImageGcFinishConsAfterHeapSkip_segments]
    simpa [gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,setIp,storeWord,
      setMemory,readOperand] using csAfter
  have csJump : afterJump.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa only [afterJump,fullImageGcFinishConsAfterAllocationJump,
      nativeCons_allocationJump_segments,
      fullImageGcFinishConsAfterAllocationSecondStore,
      nativeCons_allocationSecondStore_segments,
      fullImageGcFinishConsAfterAllocationFirstStore,
      nativeCons_allocationFirstStore_segments,
      fullImageGcFinishConsAfterAllocationXchg,
      nativeCons_allocationXchg_segments] using csStart
  have tailSteps := fullCompile_consTail_steps_246_249_250 compiled
    patchesJump csJump ipJump
  have finalEq :
      consTail250After (consTail249After (consTail246After afterJump)) =
        cons6 afterHeapSkip := calc
    _ = consTail250After (consTail249After (consTail246After afterSecond)) := by
      change consTail250After (consTail249After (consTail246After
        (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target)
          3 afterSecond))) = _
      exact consTail_after_jumpRelative _ _
    _ = consTail250After (consTail249After (consTail246After
          (cons3 afterHeapSkip))) := by
      have same : afterSecond = cons3 afterHeapSkip := by
        simpa only [afterSecond,afterHeapSkip] using semanticPrefix
      rw [same]
    _ = cons6 afterHeapSkip := consTail246_249_250_eq_cons6 _
  refine ⟨target,found,?_⟩
  rw [← finalEq]
  exact architectureSteps_append_finish prefixSteps tailSteps

private theorem fullImageGcFinishConsAfterHeapSkip_registers
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).regs =
      (gcFinish2 machine).regs := by
  rw [fullImageGcFinishConsAfterHeapSkip,
    fullImageGcFinishConsAfterHeapBranch,
    fullImageGcFinishConsAfterHeapCmp,
    nativeCons_guardSkip_registers,nativeCons_heapBranch_registers,
    nativeCons_heapCmp_registers,
    fullImageGcFinishConsAfterGuardSkip_registers]

/-- The full-image Cons return word is separated from the two boot-data heap
stores without requiring the legacy `ConsLayout` CS=0x07c0 assumption. -/
private theorem fullImageCons_return_of_bounds
    (st : State) (next : Nat)
    (ds : st.segments .ds = (0x7c0 : Word))
    (ss : st.segments .ss = (0x7c0 : Word))
    (bx : st.regs .bx = 2)
    (cx : st.regs .cx = encodeCell next)
    (heapRoom : next + 1 < 8192)
    (stackUpper : (st.regs .sp).toNat + 1 < 32768)
    (saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 324) :
    (cons6 st).ip = BitVec.ofNat 16 324 := by
  have firstNat : (consFirst st).toNat = 64512 + 4 * next := by
    unfold consFirst
    rw [ds,physical_boot_toNat,cx,encodeCell_toNat (by omega)]
    omega
  have secondNat : (consSecond st).toNat = 64514 + 4 * next := by
    unfold consSecond
    rw [ds,bx,cx,physical_boot_toNat]
    simp only [BitVec.toNat_add]
    rw [encodeCell_toNat (by omega)]
    change 31744 + (2 + (32768 + 4 * next)) % 65536 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 + (32768 + 4 * next) < 65536)]
    omega
  have returnNat : (returnAddress st).toNat =
      31744 + (st.regs .sp).toNat := by
    unfold returnAddress
    rw [ss,physical_boot_toNat]
  have firstBound : (consFirst st).toNat + 1 < 1048576 := by omega
  have secondBound : (consSecond st).toNat + 1 < 1048576 := by omega
  have returnBound : (returnAddress st).toNat + 1 < 1048576 := by omega
  have stackFirst : WordApart (returnAddress st) (consFirst st) :=
    wordApart_of_lt returnBound firstBound (by omega)
  have stackSecond : WordApart (returnAddress st) (consSecond st) :=
    wordApart_of_lt returnBound secondBound (by omega)
  change read16 (cons5 st).memory
      (physical (st.segments .ss) ((cons5 st).regs .sp)) = _
  rw [cons5_regs,cons5_memory,cons3_memory]
  change read16 (write16 (write16 st.memory (consFirst st) (st.regs .di))
      (consSecond st) (st.regs .ax)) (returnAddress st) = _
  rw [read16_frame stackSecond.1 stackSecond.2.1 stackSecond.2.2.1
      stackSecond.2.2.2,
    read16_frame stackFirst.1 stackFirst.2.1 stackFirst.2.2.1
      stackFirst.2.2.2]
  exact saved

/-- Executable facts at the actual `cons6` endpoint, exported for the raw324
adjustment instead of being re-assumed by its caller. -/
structure FullImageGcCons6Executable (image : Image) (machine : State) : Prop where
  runtimePatches : RuntimePatchesLoaded image machine
  codeSegment : machine.segments .cs =
    BitVec.ofNat 16 image.executionSegment
  entry : machine.ip = BitVec.ofNat 16 324

private theorem cons6_segments_eq (st : State) :
    (cons6 st).segments = st.segments := by
  rfl

/-- The actual sixteen-step route exports the executable raw324 entry facts.
The proof reuses the same explicit stack-store and boot-data store frames as
the trace theorem; no loaded-code or return-IP premise is added afterward. -/
theorem FullImageGcRecursivePost.actualFinishToCons6Executable {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 16 afterCdr
        (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)) ∧
      FullImageGcCons6Executable image
        (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)) := by
  obtain ⟨target,found,steps⟩ :=
    cdrPost.actualFinishToCons6 compiled transport resources
  let start := fullImageGcFinishConsAfterHeapSkip afterCdr target
  have patchesStart : RuntimePatchesLoaded image start := by
    exact cdrPost.runtimePatches_afterHeapSkip compiled transport
  have patches1 : RuntimePatchesLoaded image (cons1 start) := by
    simpa [RuntimePatchesLoaded,cons1,SectorLisp.X86.execute,setReg,setIp]
      using patchesStart
  have dsStart : start.segments .ds = BitVec.ofNat 16 0x07c0 := by
    have dsAfter : afterCdr.segments .ds = BitVec.ofNat 16 0x07c0 := by
      rw [cdrPost.segments]
      exact transport.entry.dataSegment
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).segments .ds = _
    rw [fullImageGcFinishConsAfterHeapSkip_segments]
    simpa [gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,readOperand] using dsAfter
  have ds1 : (cons1 start).segments .ds = BitVec.ofNat 16 0x07c0 := by
    simpa [cons1,SectorLisp.X86.execute,setReg,setIp] using dsStart
  have patches2 : RuntimePatchesLoaded image (cons2 start) := by
    apply patches1.data_word_frame (fullCompile_loaderCertificate compiled).addresses
      ds1 (offset := start.regs .cx) (value := start.regs .di)
    simp [cons1,cons2,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,
      writeOperand,readOperand,effectiveOffset]
  have ds2 : (cons2 start).segments .ds = BitVec.ofNat 16 0x07c0 := by
    simpa [cons1,cons2,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,
      writeOperand,effectiveOffset] using dsStart
  have patches3 : RuntimePatchesLoaded image (cons3 start) := by
    apply patches2.data_word_frame (fullCompile_loaderCertificate compiled).addresses
      ds2 (offset := start.regs .bx + start.regs .cx)
      (value := start.regs .ax)
    simp [cons1,cons2,cons3,SectorLisp.X86.execute,setReg,setIp,storeWord,
      setMemory,writeOperand,readOperand,effectiveOffset,BitVec.add_comm]
  have finalMemory : (cons6 start).memory = (cons3 start).memory := rfl
  have patchesFinal : RuntimePatchesLoaded image (cons6 start) := by
    intro offset byte member
    rw [finalMemory]
    exact patches3 offset byte member
  have csStart : start.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    have csAfter : afterCdr.segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [cdrPost.segments]
      exact transport.entry.codeSegment
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).segments .cs = _
    rw [fullImageGcFinishConsAfterHeapSkip_segments]
    simpa [gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,readOperand] using csAfter
  have csFinal : (cons6 start).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [cons6_segments_eq]
    exact csStart
  have entry : afterCdr.ip = BitVec.ofNat 16 320 :=
    cdrPost.returned.trans transport.entry.returnAddress
  have ssStart : start.segments .ss = (0x7c0 : Word) := by
    have ssAfter : afterCdr.segments .ss = (0x7c0 : Word) := by
      rw [cdrPost.segments]
      exact transport.entry.stackSegment
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).segments .ss = _
    rw [fullImageGcFinishConsAfterHeapSkip_segments]
    simpa [gcFinish2,gcFinish1,SectorLisp.X86.execute,setReg,setIp,
      storeWord,setMemory,readOperand] using ssAfter
  have bxStart : start.regs .bx = 2 := by
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).regs .bx = _
    rw [fullImageGcFinishConsAfterHeapSkip_registers,gc_finish_entry_regs,
      cdrPost.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact transport.bx
  have cxStart : start.regs .cx = encodeCell outNext := by
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).regs .cx = _
    rw [fullImageGcFinishConsAfterHeapSkip_registers,gc_finish_entry_regs]
    exact cdrPost.staged.frontier
  have stackUpper : (start.regs .sp).toNat + 1 < 32768 := by
    change ((fullImageGcFinishConsAfterHeapSkip afterCdr target).regs .sp).toNat + 1 < _
    rw [fullImageGcFinishConsAfterHeapSkip_registers,gc_finish_entry_regs,
      cdrPost.sp]
    rw [if_neg (by decide : Reg.sp ≠ Reg.di)]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (((child.regs .sp).toNat + 2) % 65536) + 1 < 32768
    have upper := transport.savedCarUpper
    have bound := (child.regs .sp).isLt
    rw [Nat.mod_eq_of_lt (by omega : (child.regs .sp).toNat + 2 < 65536)]
    omega
  have savedStart : loadWord start .ss (start.regs .sp) =
      BitVec.ofNat 16 324 := by
    change read16 start.memory (physical (start.segments .ss) (start.regs .sp)) = _
    rw [show start.memory = (gcFinish2 afterCdr).memory by
      exact fullImageGcFinishConsAfterHeapSkip_memory afterCdr target]
    rw [show start.segments = (gcFinish2 afterCdr).segments by
      exact fullImageGcFinishConsAfterHeapSkip_segments afterCdr target]
    rw [show start.regs .sp = (gcFinish2 afterCdr).regs .sp by
      exact congrFun (fullImageGcFinishConsAfterHeapSkip_registers afterCdr target) .sp]
    rw [gc_finish_call_memory afterCdr entry]
    rw [show (gcFinish2 afterCdr).segments = afterCdr.segments by rfl]
    rw [gc_finish_entry_regs,if_neg (by decide : Reg.sp ≠ Reg.di)]
    rw [write16_at]
    change (BitVec.ofNat 16 324) = BitVec.ofNat 16 324
    rfl
  have ipFinal : (cons6 start).ip = BitVec.ofNat 16 324 :=
    fullImageCons_return_of_bounds start outNext dsStart ssStart bxStart cxStart
      resources.heapRoom stackUpper savedStart
  exact ⟨target,found,steps,patchesFinal,csFinal,ipFinal⟩

/-- Caller-visible semantic facts at the concrete `cons6` endpoint.  This
does not yet claim the following GC adjustment or the outer recursive return:
it identifies exactly the fresh mapped cell, advanced frontier, restored stack
and mapped cdr word established by the sixteen decoded actions. -/
structure FullImageGcCons6Result (child out : State) (mark base next : Nat)
    (cdrRoot : Ptr) : Prop where
  resultWord : out.regs .ax = encodeCell next
  frontierWord : out.regs .cx = encodeCell (next+1)
  stack : out.regs .sp = child.regs .sp + BitVec.ofNat 16 4
  mappedCdr : out.regs .di = encodeGcPtr mark base cdrRoot

theorem FullImageGcRecursivePost.cons6ResultAt
    {image : Image} {child afterCdr : State} {outHeap : Heap}
    {mark base next outNext cdrSteps target : Nat} {cdrRoot : Ptr}
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot) :
    FullImageGcCons6Result child
      (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))
      mark base outNext cdrRoot := by
  let afterHeapSkip := fullImageGcFinishConsAfterHeapSkip afterCdr target
  have cxSkip : afterHeapSkip.regs .cx = encodeCell outNext := by
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).regs .cx = _
    rw [fullImageGcFinishConsAfterHeapSkip_registers,gc_finish_entry_regs]
    exact cdrPost.staged.frontier
  have axResult : (cons6 afterHeapSkip).regs .ax = encodeCell outNext := by
    rw [cons6_regs,cxSkip]
  have cxResult : (cons6 afterHeapSkip).regs .cx = encodeCell (outNext+1) := by
    rw [cons6_regs,cxSkip,encodeCell_succ]
  have spResult : (cons6 afterHeapSkip).regs .sp =
      child.regs .sp + BitVec.ofNat 16 4 := by
    rw [cons6_regs]
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).regs .sp + 2 = _
    rw [fullImageGcFinishConsAfterHeapSkip_registers,gc_finish_entry_regs,
      cdrPost.sp]
    simp [BitVec.add_assoc,BitVec.ofNat_add_ofNat]
  have diResult : (cons6 afterHeapSkip).regs .di =
      encodeGcPtr mark base cdrRoot := by
    rw [cons6_regs]
    change (fullImageGcFinishConsAfterHeapSkip afterCdr target).regs .ax = _
    rw [fullImageGcFinishConsAfterHeapSkip_registers,gc_finish_entry_regs]
    exact cdrPost.rootWord
  exact ⟨axResult,cxResult,spResult,diResult⟩

/-- The caller-visible post after the raw324 adjustment.  The final IP is the
actual word popped by RET; this contract does not invent an outer caller. -/
structure FullImageGcAdjustedResult (child before out : State)
    (mark base next : Nat) : Prop where
  resultWord : out.regs .ax = encodeGcPtr mark base (.cell next)
  stack : out.regs .sp = child.regs .sp + BitVec.ofNat 16 6
  returned : out.ip = loadWord before .ss (before.regs .sp)

/-- Once the three state facts not yet exported by the recursive Cons theorem
are supplied, the concrete sixteen-step finish composes with the three decoded
adjustment instructions.  Keeping this trace obligation separate prevents
elaboration from unfolding the entire semantic post at once. -/
theorem FullImageGcRecursivePost.actualFinishThroughAdjust_steps {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps target : Nat}
    {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext)
    (found : lookupLabel image.labels 6 = .ok target)
    (adjustLoaded : RuntimePatchesLoaded image
      (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)))
    (adjustCs :
      (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)).segments .cs =
        BitVec.ofNat 16 image.executionSegment)
    (adjustEntry :
      (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)).ip =
        BitVec.ofNat 16 324) :
    let before := cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)
    ArchitectureCore.Steps 19 afterCdr (gcAdjust3 before) := by
  dsimp only
  let before := cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)
  obtain ⟨actualTarget,actualFound,finishSteps⟩ :=
    cdrPost.actualFinishToCons6 compiled transport resources
  have same : actualTarget = target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actualTarget
  have adjust := fullCompile_gcAdjust_steps compiled adjustLoaded
    adjustCs adjustEntry
  exact architectureSteps_append_finish finishSteps adjust.1

/-- The executable post exported by the actual Cons route discharges all
three raw324 prerequisites.  The adjustment trace therefore no longer asks a
caller to re-assume runtime bytes, CS or the return-to-324 fact. -/
theorem FullImageGcRecursivePost.actualFinishThroughAdjust_auto {text : String}
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat}
    {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (cdrPost : FullImageGcRecursivePost image child afterCdr outHeap mark base
      next outNext cdrSteps cdrRoot)
    (resources : FullImageGcFinishResources image afterCdr outNext) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 19 afterCdr
        (gcAdjust3 (cons6
          (fullImageGcFinishConsAfterHeapSkip afterCdr target))) := by
  obtain ⟨target,found,_,executable⟩ :=
    cdrPost.actualFinishToCons6Executable compiled transport resources
  refine ⟨target,found,?_⟩
  exact cdrPost.actualFinishThroughAdjust_steps compiled transport resources
    found executable.runtimePatches executable.codeSegment executable.entry

/-- A strengthened recursive post feeds the complete concrete finish without
reintroducing any of the resource facts dropped by the legacy interface. -/
theorem FullImageGcRecursiveOwnedPost.actualFinishThroughAdjust_auto
    {text : String} {image : Image}
    {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat}
    {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr outHeap mark
      base next outNext cdrSteps cdrRoot) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Steps 19 afterCdr
        (gcAdjust3 (cons6
          (fullImageGcFinishConsAfterHeapSkip afterCdr target))) := by
  have resources := owned.toFinishOwner.toFinishResources transport owned.post
  exact owned.post.actualFinishThroughAdjust_auto compiled transport resources

/-- The semantic half of the raw324 adjustment is state-generic.  It consumes
the already-published cons6 register post and the staged bounds, and therefore
does not assume a successful outer return trace. -/
theorem FullImageGcCons6Result.adjusted
    {child before : State} {mark base next : Nat} {cdrRoot : Ptr}
    (consResult : FullImageGcCons6Result child before mark base next cdrRoot)
    (siBefore : before.regs .si = encodeCell base)
    (dxBefore : before.regs .dx = encodeCell mark)
    (order : mark ≤ base) (lower : base ≤ next) (capacity : next < 8192) :
    FullImageGcAdjustedResult child before (gcAdjust3 before) mark base next := by
  have adjustedWord : (gcAdjust3 before).regs .ax =
      encodeGcPtr mark base (.cell next) := by
    rw [gc_adjust_regs,consResult.resultWord,siBefore,dxBefore]
    exact gc_adjust_pointer order lower capacity
  have adjustedStack : (gcAdjust3 before).regs .sp =
      child.regs .sp + BitVec.ofNat 16 6 := by
    rw [gc_adjust_regs,consResult.stack]
    simp [BitVec.add_assoc,BitVec.ofNat_add_ofNat]
  exact ⟨adjustedWord,adjustedStack,gc_adjust_return before⟩

/-- The raw cdr transport and owned cdr result determine both the concrete
nineteen-step Cons/adjust trace and its caller-visible adjusted result. -/
theorem FullImageGcRecursiveOwnedPost.actualFinishAdjusted
    {text : String} {image : Image}
    {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext cdrSteps : Nat}
    {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap
      mark base next carRoot cdr)
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr outHeap mark
      base next outNext cdrSteps cdrRoot) :
    ∃ target,
      lookupLabel image.labels 6 = .ok target ∧
      let before := cons6
        (fullImageGcFinishConsAfterHeapSkip afterCdr target)
      ArchitectureCore.Steps 19 afterCdr (gcAdjust3 before) ∧
      FullImageGcAdjustedResult child before (gcAdjust3 before) mark base
        outNext := by
  obtain ⟨target,found,steps⟩ :=
    owned.actualFinishThroughAdjust_auto compiled transport
  let start := fullImageGcFinishConsAfterHeapSkip afterCdr target
  let before := cons6 start
  have consResult := owned.post.cons6ResultAt (target := target)
  have siBefore : before.regs .si = encodeCell base := by
    change (cons6 start).regs .si = _
    rw [cons6_regs]
    change start.regs .si = _
    rw [show start.regs = (gcFinish2 afterCdr).regs from
      fullImageGcFinishConsAfterHeapSkip_registers afterCdr target,
      gc_finish_entry_regs,
      owned.post.registers .si (by decide) (by decide) (by decide)
        (by decide)]
    exact transport.si
  have dxBefore : before.regs .dx = encodeCell mark := by
    change (cons6 start).regs .dx = _
    rw [cons6_regs]
    change start.regs .dx = _
    rw [show start.regs = (gcFinish2 afterCdr).regs from
      fullImageGcFinishConsAfterHeapSkip_registers afterCdr target,
      gc_finish_entry_regs,
      owned.post.registers .dx (by decide) (by decide) (by decide)
        (by decide)]
    exact transport.entry.markWord
  have adjusted := consResult.adjusted siBefore dxBefore
    owned.post.staged.order owned.post.staged.lower (by
      have := owned.heapRoom
      omega)
  exact ⟨target,found,steps,adjusted⟩

/-- The supplied fresh parent run reaches the adjusted post-Cons result after
both exact predecessor-fuel recursive calls. -/
theorem fullImageGc_fresh_body_adjusted_from_run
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
    ∃ rp rq child afterCar carSteps afterCdr cdrSteps target,
      ArchitectureCore.Steps
        (11+carSteps+3+cdrSteps+19) st
        (gcAdjust3 (cons6
          (fullImageGcFinishConsAfterHeapSkip afterCdr target))) ∧
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      FullImageGcRecursiveOwnedPost image child afterCar rp.heap mark base next
        rp.next carSteps rp.root ∧
      FullImageGcCdrRawTransport image afterCar (gcCdr3 afterCar) src rp.heap
        mark base rp.next rp.root cdr ∧
      FullImageGcRecursiveOwnedPost image (gcCdr3 afterCar) afterCdr rq.heap
        mark base rp.next rq.next cdrSteps rq.root ∧
      lookupLabel image.labels 6 = .ok target ∧
      let before := cons6
        (fullImageGcFinishConsAfterHeapSkip afterCdr target)
      ArchitectureCore.Steps 19 afterCdr (gcAdjust3 before) ∧
      FullImageGcAdjustedResult (gcCdr3 afterCar) before
        (gcAdjust3 before) mark base rq.next ∧
      FullImageGcFreshPrefixFrame st child := by
  obtain ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,bodyPrefix,carRun,
      cdrRun,fresh,nextFresh,result,carOwned,rawTransport,cdrOwned,prefixFrame⟩ :=
    fullImageGc_fresh_children_owned_from_run compiled sourceChildren closed
      notOld source copyRun agree entry dataBytes bx si direction stackBudget
      parentFinishRoom staticBound ih
  obtain ⟨target,found,finishSteps,adjusted⟩ :=
    cdrOwned.actualFinishAdjusted compiled rawTransport
  have total := gcArchitectureSteps_append (gcArchitectureSteps_append
    (gcArchitectureSteps_append (gcArchitectureSteps_append bodyPrefix
      carOwned.post.trace) rawTransport.route) cdrOwned.post.trace) finishSteps
  exact ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,target,total,carRun,
    cdrRun,result,carOwned,rawTransport,cdrOwned,found,finishSteps,adjusted,prefixFrame⟩

/-- Reconnect a concrete car post to its cdr child.  Abstract success is
constructed from `Represents`; the generalized machine interface then yields
the recursive cdr post.  No successful cdr execution history is assumed. -/
theorem FullImageGcRecursivePost.secondFreshCdrRecursiveLayer
    {image : Image} {carBefore afterCar child : State}
    {src heap : Heap} {mark base initialNext next carSteps : Nat}
    {carRoot cdr : Ptr} {cdrValue : Value}
    (carPost : FullImageGcRecursivePost image carBefore afterCar heap mark base
      initialNext next carSteps carRoot)
    (transport : FullImageFreshGcCdrTransport image afterCar child src heap
      mark base next carRoot cdr cdrValue)
    (childRecursiveBudget : FullImageGcRecursiveStackBudget
      (cdrValue.depth+1) child)
    (refines : FullImageGcMachineRefines image) :
    ∃ r out steps,
      ArchitectureCore.Steps 3 afterCar child ∧
      FullImageGcRecursiveMeasure src cdr next (cdrValue.depth+1)
        (child.regs .sp).toNat ∧
      copy src mark (cdrValue.depth+1) heap next cdr = some r ∧
      next ≤ r.next ∧
      PtrInHeap r.next carRoot ∧ C.Allowed mark base r.next carRoot ∧
      PtrInHeap r.next r.root ∧ C.Allowed mark base r.next r.root ∧
      FullImageGcRecursivePost image child out r.heap mark base next r.next
        steps r.root := by
  obtain ⟨r,run,lower,capacity,_⟩ := copy_complete (mark := mark)
    transport.represents (stagedHeap_freshFrom transport.entry.staged)
    (by
      have := transport.entry.staged.order
      have := transport.entry.staged.lower
      omega)
    (show cdrValue.depth < cdrValue.depth+1 by omega)
  obtain ⟨out,steps,post⟩ := refines transport.sourceChildren transport.closed
    run transport.agree transport.entry transport.bx transport.si
    transport.direction childRecursiveBudget (by
      have := transport.heapBudget
      omega)
  have rootPost := transport.recursiveRootPost run
  exact ⟨r,out,steps,transport.route,transport.measure,run,rootPost.1,
    rootPost.2.1,rootPost.2.2.1,rootPost.2.2.2.1,
    rootPost.2.2.2.2,post⟩

/-- The second recursive (cdr) layer preserves the owned finish resources.
The extra-cell budget is explicit, while `DataBytesLoaded` and the 16416
entry floor are transported from the owned car result through the actual
POP/PUSH/CALL bodyPrefix.  Consequently the returned post can feed the automatic
nineteen-Step Cons finish without reconstructing resources from history. -/
theorem FullImageGcRecursiveOwnedPost.secondFreshCdrRecursiveOwnedLayer
    {text : String} {image : Image} {carBefore afterCar : State}
    {src heap : Heap} {mark base initialNext next carSteps : Nat}
    {carRoot cdr : Ptr} {cdrValue : Value}
    (compiled : Full.compile text = .ok image)
    (carOwned : FullImageGcRecursiveOwnedPost image carBefore afterCar heap
      mark base initialNext next carSteps carRoot)
    (handoff : FullImageFreshGcCarCdrHandoff image afterCar src heap mark base
      next carRoot cdr cdrValue)
    (cdrHeapFinishBudget : next + cdrValue.cells + 1 < 8192)
    (cdrRecursiveBudget : FullImageGcRecursiveStackBudget
      (cdrValue.depth+1) (gcCdr3 afterCar))
    (staticBound : image.initialHeap.size ≤ base)
    (refines : FullImageGcMachineRefinesWithFinishAt image
      (cdrValue.depth+1)) :
    ∃ r out steps,
      ArchitectureCore.Steps 3 afterCar (gcCdr3 afterCar) ∧
      FullImageGcRecursiveMeasure src cdr next (cdrValue.depth+1)
        ((gcCdr3 afterCar).regs .sp).toNat ∧
      copy src mark (cdrValue.depth+1) heap next cdr = some r ∧
      next ≤ r.next ∧
      PtrInHeap r.next carRoot ∧ C.Allowed mark base r.next carRoot ∧
      PtrInHeap r.next r.root ∧ C.Allowed mark base r.next r.root ∧
      FullImageGcRecursiveOwnedPost image (gcCdr3 afterCar) out r.heap mark
        base next r.next steps r.root := by
  let transport : FullImageFreshGcCdrTransport image afterCar
      (gcCdr3 afterCar) src heap mark base next carRoot cdr cdrValue :=
    carOwned.post.buildCdrTransport compiled handoff
      (carOwned.dataBytes_afterCdrPrefix compiled handoff.toRaw)
  obtain ⟨r,run,lower,capacity,_⟩ := copy_complete (mark := mark)
    transport.represents (stagedHeap_freshFrom transport.entry.staged)
    (by
      have := transport.entry.staged.order
      have := transport.entry.staged.lower
      omega)
    (show cdrValue.depth < cdrValue.depth+1 by omega)
  have finishRoom : r.next + 1 < 8192 := by
    have := cdrHeapFinishBudget
    omega
  have childData : DataBytesLoaded image (gcCdr3 afterCar) :=
    carOwned.dataBytes_afterCdrPrefix compiled handoff.toRaw
  obtain ⟨out,steps,post⟩ := refines transport.sourceChildren transport.closed
    run transport.agree
    transport.entry transport.bx transport.si
    transport.direction cdrRecursiveBudget (by omega) childData finishRoom staticBound
  have rootPost := transport.recursiveRootPost run
  exact ⟨r,out,steps,transport.route,transport.measure,run,rootPost.1,
    rootPost.2.1,rootPost.2.2.1,rootPost.2.2.2.1,
    rootPost.2.2.2.2,post⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.recursive_room
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.prefixSemanticTransport
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.childDiPre
#print axioms SlispCompiler.Correctness.fullImageGcFreshRoute_stagedHeap
#print axioms SlispCompiler.Correctness.fullImageGcFreshRoute_sp
#print axioms SlispCompiler.Correctness.fullImageGcFreshRoute_si
#print axioms SlispCompiler.Correctness.gcFreshPrefix_si
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.freshCandidate_of_cell
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.freshRelocation308
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.relocation_staged
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.relocation_markWord
#print axioms SlispCompiler.Correctness.relocation_stackBudget
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.landFreshChildAt
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.landFreshChild
#print axioms SlispCompiler.Correctness.FullImageFreshGcLanded.existsChildTransport
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.buildChildTransport
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.buildChildTransportWithInvariant
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.firstFreshCarRecursiveLayer
#print axioms SlispCompiler.Correctness.FullImageFreshGcPre.firstFreshCarRecursiveOwnedLayer
#print axioms SlispCompiler.Correctness.buildRuntime_gcCdr_value
#print axioms SlispCompiler.Correctness.fullCompile_gcCdr_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcCdr_step_315
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcCdr_step_316
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcCdr_step_317
#print axioms SlispCompiler.Correctness.buildRuntime_gcFinish_value
#print axioms SlispCompiler.Correctness.fullCompile_gcFinish_originalWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcFinish_step_320
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_gcFinish_step_321
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualCdrRoute
#print axioms SlispCompiler.Correctness.FullImageGcCarCdrRawHandoff.savedWords
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.buildCdrEntry
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.buildCdrTransport
#print axioms SlispCompiler.Correctness.FullImageFreshGcCdrTransport.measure
#print axioms SlispCompiler.Correctness.copy_root_ptrInHeap
#print axioms SlispCompiler.Correctness.FullImageFreshGcCdrTransport.recursiveRootPost
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishEntry
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishPatchCmp
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishToHeapCmp
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishToAllocation
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishToRuntimeTail
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishToCons6
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishToCons6Executable
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveFinishOwner.toFinishResources
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.cons6ResultAt
#print axioms SlispCompiler.Correctness.buildRuntime_gcAdjust_value
#print axioms SlispCompiler.Correctness.fullCompile_gcAdjust_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_gcAdjust_steps
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishThroughAdjust_steps
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.actualFinishThroughAdjust_auto
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.actualFinishThroughAdjust_auto
#print axioms SlispCompiler.Correctness.FullImageGcCons6Result.adjusted
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.secondFreshCdrRecursiveLayer
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.dataBytes_afterCdrPrefix
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.cdrEntryStackFloor
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.secondFreshCdrRecursiveOwnedLayer
