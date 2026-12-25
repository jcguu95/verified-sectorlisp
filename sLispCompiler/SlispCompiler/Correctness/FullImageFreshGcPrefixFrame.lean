import SlispCompiler.Correctness.FullImageFreshGcRecursivePost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Concrete caller frame after the native fresh route and raw308 PUSH/MOV/CALL.
It records no successful history; actual Steps are supplied independently by
fetch/decode proofs and paired with these state equalities. -/
structure FullImageGcFreshPrefixFrame (before child : State) : Prop where
  sp : child.regs .sp = before.regs .sp-4
  registers : ∀ reg, reg ≠ .di → reg ≠ .sp → child.regs reg = before.regs reg
  segments : child.segments = before.segments
  direction : child.flags.direction = before.flags.direction
  stores : ∃ first second : Word, child.memory =
    write16 (write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-2)) first)
      (physical (before.segments .ss) (before.regs .sp-4)) second

private theorem freshPrefix_sp (st : State) :
    (gcFresh312After (gcFresh310After (gcFresh308After st))).regs .sp = st.regs .sp-4 := by
  change st.regs .sp-BitVec.ofNat 16 2-BitVec.ofNat 16 2 =
    st.regs .sp-BitVec.ofNat 16 4
  rw [BitVec.sub_sub,show BitVec.ofNat 16 2+BitVec.ofNat 16 2 = BitVec.ofNat 16 4 by decide]

private theorem freshPrefix_registers (st : State) (reg : Reg)
    (notDi : reg ≠ .di) (notSp : reg ≠ .sp) :
    (gcFresh312After (gcFresh310After (gcFresh308After st))).regs reg = st.regs reg := by
  cases reg <;> first
    | exact False.elim (notDi rfl)
    | exact False.elim (notSp rfl)
    | rfl

private theorem freshPrefix_segments (st : State) :
    (gcFresh312After (gcFresh310After (gcFresh308After st))).segments = st.segments := rfl

private theorem freshPrefix_direction (st : State) :
    (gcFresh312After (gcFresh310After (gcFresh308After st))).flags.direction = st.flags.direction := rfl

private theorem freshPrefix_stores (st : State) :
    ∃ first second : Word,
      (gcFresh312After (gcFresh310After (gcFresh308After st))).memory =
        write16 (write16 st.memory
          (physical (st.segments .ss) (st.regs .sp-2)) first)
          (physical (st.segments .ss) (st.regs .sp-4)) second := by
  refine ⟨loadWord st .ds (st.regs .bx+st.regs .di),st.ip+7,?_⟩
  simp [gcFresh312After,gcFresh312Instruction,gcFresh310After,
    gcFresh310Instruction,gcFresh308After,gcFresh308Instruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,
    setIp,storeWord,setMemory,BitVec.sub_sub,BitVec.add_assoc]

/-- Both native conditional branches preserve the caller frame; the actual
fresh PUSH/CALL decreases SP by four bytes and changes only DI otherwise. -/
theorem fullImageGcFreshPrefix_frame (st : State) (target : Nat) :
    FullImageGcFreshPrefixFrame st
      (gcFresh312After (gcFresh310After (gcFresh308After
        (fullImageGcFreshRouteAfter st target 308)))) := by
  have frame := fullImageGcFreshRouteAfter_readonly st target 308
  refine ⟨?_,?_,(freshPrefix_segments _).trans frame.segments,
    (freshPrefix_direction _).trans frame.direction,?_⟩
  · rw [freshPrefix_sp,frame.registers]
  · intro reg notDi notSp
    exact (freshPrefix_registers _ reg notDi notSp).trans (congrFun frame.registers reg)

  · obtain ⟨first,second,stored⟩ := freshPrefix_stores
      (fullImageGcFreshRouteAfter st target 308)
    refine ⟨first,second,?_⟩
    simpa only [frame.memory,frame.segments,frame.registers] using stored

/-- Transport the real three-instruction child endpoint through a read-only
native prefix. This connects event construction to the caller store frame
without replacing its endpoint by an independent successful Core history. -/
theorem fullImageGcFreshPrefix_frame_of_readonly {before middle child : State}
    (childArch : child = gcFresh312After (gcFresh310After (gcFresh308After middle)))
    (registers : middle.regs = before.regs) (segments : middle.segments = before.segments)
    (direction : middle.flags.direction = before.flags.direction)
    (memory : middle.memory = before.memory) : FullImageGcFreshPrefixFrame before child := by
  rw [childArch]
  refine ⟨?_,?_,(freshPrefix_segments middle).trans segments,
    (freshPrefix_direction middle).trans direction,?_⟩
  · rw [freshPrefix_sp,registers]
  · intro reg notDi notSp
    exact (freshPrefix_registers middle reg notDi notSp).trans (congrFun registers reg)
  · obtain ⟨first,second,stored⟩ := freshPrefix_stores middle
    exact ⟨first,second,by simpa only [memory,segments,registers] using stored⟩

#print axioms SlispCompiler.Correctness.fullImageGcFreshPrefix_frame
end SlispCompiler.Correctness
