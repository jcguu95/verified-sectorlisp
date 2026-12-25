import SlispCompiler.Correctness.FullImageGcMoveBytes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A real original runtime prefix suffices when its decoder consumes that
prefix under every possible fetched suffix. -/
theorem fullImageGcOriginal_core_step {image : Image} {st : State}
    {offset count length : Nat} {instruction : Instruction}
    (loaded : RuntimeOriginalWindowLoaded image st offset count)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ip : st.ip=BitVec.ofNat 16 offset) (countBound : count ≤ 6)
    (bound : offset+count ≤ 471)
    (certificate : ∀ suffix, decode
      (((List.range count).map (fun i => binaryByte (offset+i)))++suffix)=
        some (instruction,length)) :
    ArchitectureCore.Step st (execute instruction length st) := by
  have fetched := fetch_runtimeOriginalWindow_prefix loaded cs ip countBound
    (by rw [Binary.size]; omega)
  have core := certificate ((fetch st).drop count)
  rw [← fetched,List.take_append_drop] at core
  have decoded : ArchitectureCore.decode (fetch st)=
      some (.base (.base (.base (.core instruction))),length) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode FullCore.decode
    rw [core]
  exact ⟨.base (.base (.base (.core instruction))),length,decoded,
    .base false (.base (.base (.core instruction))) length st⟩

/-- The real byte-count preparation at raw455..461 under relocated CS. -/
theorem fullCompile_gc_move_prep_steps {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=455) : ArchitectureCore.Steps 4 st (gcMovePrep4 st) := by
  have ip1 : (gcMovePrep1 st).ip=457 := by change st.ip+2=457; rw [entry]; rfl
  have ip2 : (gcMovePrep2 st).ip=459 := by
    change (byteAluData (setIp (gcMovePrep1 st) ((gcMovePrep1 st).ip+2)) .add .dl
      (readByteOperand (gcMovePrep1 st) (.reg .dl))).ip=459
    rw [byteAlu_ip]; change (gcMovePrep1 st).ip+2=459; rw [ip1]; rfl
  have ip3 : (gcMovePrep3 st).ip=461 := by
    change (gcMovePrep2 st).ip+2=461; rw [ip2]; rfl
  have runtime1 : RuntimePatchesLoaded image (gcMovePrep1 st) := runtime
  have runtime2 : RuntimePatchesLoaded image (gcMovePrep2 st) := runtime
  have runtime3 : RuntimePatchesLoaded image (gcMovePrep3 st) := runtime
  exact .succ (fullImageGcOriginal_core_step
      (fullCompile_gcCall_originalWindow compiled runtime (by decide) (by decide))
      cs entry (by decide) (by decide) (by intro suffix; rfl))
    (.succ (fullImageGcOriginal_core_step
      (fullCompile_gcCall_originalWindow compiled runtime1 (by decide) (by decide))
      cs ip1 (by decide) (by decide) (by intro suffix; rfl))
      (.succ (fullImageGcOriginal_core_step
        (fullCompile_gcCall_originalWindow compiled runtime2 (by decide) (by decide))
        cs ip2 (by decide) (by decide) (by intro suffix; rfl))
        (.succ (fullImageGcOriginal_core_step
          (fullCompile_gcCall_originalWindow compiled runtime3 (by decide) (by decide))
          cs ip3 (by decide) (by decide) (by intro suffix; rfl)) (.zero _))))

private theorem gcMove1_segments (st : State) : (gcMove1 st).segments=st.segments := by
  rw [gcMove1,execute_repMovsb]; exact repMovsbData_segments st

private theorem gcMove1_ip {st : State} (entry : st.ip=463) :
    (gcMove1 st).ip=465 := by
  rw [gcMove1,execute_repMovsb]; change st.ip+2=465; rw [entry]; rfl

private theorem fullCompile_gc_rep_step {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=463) : ArchitectureCore.Step st (gcMove1 st) := by
  exact fullImageGcOriginal_core_step
    (fullCompile_gcCall_originalWindow compiled runtime (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix; rfl)

attribute [local irreducible] gcMove1

/-- REP/MOV/POP/RET are fetched individually; the real REP destination frame
preserves the executable bytes used by its three successors. -/
theorem fullCompile_gc_move_steps {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=463) (forward : st.flags.direction=false)
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536) :
    ArchitectureCore.Steps 4 st (gcMove4 st) := by
  have runtime1 : RuntimePatchesLoaded image (gcMove1 st) := by
    simpa only [gcMove1] using runtime.fullImage_gc_rep compiled forward ds es
      sourceBound destinationBound
  have runtime2 : RuntimePatchesLoaded image (gcMove2 st) := runtime1
  have runtime3 : RuntimePatchesLoaded image (gcMove3 st) := runtime1
  have segments := gcMove1_segments st
  have cs1 : (gcMove1 st).segments .cs=BitVec.ofNat 16 image.executionSegment := by
    rw [segments]; exact cs
  have ip1 := gcMove1_ip entry
  have ip2 : (gcMove2 st).ip=467 := by change (gcMove1 st).ip+2=467; rw [ip1]; rfl
  have ip3 : (gcMove3 st).ip=468 := by change (gcMove2 st).ip+1=468; rw [ip2]; rfl
  have movWindow := (fullCompile_gcCall_originalWindow compiled runtime1
    (offset := 465) (by decide) (by decide)).subwindow
    (skip := 0) (kept := 2) (by decide)
  have popWindow := (fullCompile_gcCall_originalWindow compiled runtime2
    (offset := 465) (by decide) (by decide)).subwindow
    (skip := 2) (kept := 1) (by decide)
  have retWindow := (fullCompile_gcCall_originalWindow compiled runtime3
    (offset := 465) (by decide) (by decide)).subwindow
    (skip := 3) (kept := 1) (by decide)
  exact .succ (fullCompile_gc_rep_step compiled runtime cs entry)
    (.succ (fullImageGcOriginal_core_step movWindow cs1 ip1 (by decide) (by decide)
      (by intro suffix; rfl))
      (.succ (fullImageGcOriginal_core_step popWindow cs1 ip2 (by decide) (by decide)
        (by intro suffix; cases suffix <;> rfl))
        (.succ (fullImageGcOriginal_core_step retWindow cs1 ip3 (by decide) (by decide)
          (by intro suffix; rfl)) (.zero _))))

#print axioms SlispCompiler.Correctness.fullImageGcOriginal_core_step
#print axioms SlispCompiler.Correctness.fullCompile_gc_move_prep_steps
#print axioms SlispCompiler.Correctness.fullCompile_gc_move_steps
end SlispCompiler.Correctness
