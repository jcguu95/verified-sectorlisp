import SlispCompiler.Correctness.FullImageFreshGcPrefix

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

/-- The actual PUSH/MOV/CALL prefix preserves the data image under physical
stack separation, independently of semantic and collector register facts. -/
theorem DataBytesLoaded.fullImage_gcFresh_prefix
    {text : String} {image : Image} {st : State}
    (compiled : Full.compile text = .ok image)
    (loaded : DataBytesLoaded image st)
    (ds : st.segments .ds = 0x7c0)
    (ss : st.segments .ss = 0x7c0)
    (stackFloor : 16416 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    DataBytesLoaded image (gcFresh312After (gcFresh310After (gcFresh308After st))) := by
  have sp2Nat := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have pushUpper : (st.regs .sp-2).toNat+1 < 32768 := by
    change (st.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
    rw [sp2Nat]
    omega
  let pushBefore := setReg (setIp st (st.ip+2)) .sp (st.regs .sp-2)
  have pushLayout : FullImageDataStackWordLayout pushBefore
      (st.regs .sp-2) := by
    refine ⟨?_,?_,?_,pushUpper⟩
    · simpa [pushBefore,setReg,setIp] using ds
    · simpa [pushBefore,setReg,setIp] using ss
    · change 512 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2Nat]
      omega
  have dataPushStore := loaded.fullImage_stack_store compiled
    (st := pushBefore) (offset := st.regs .sp-2)
    (value := readOperand st (.memory ⟨some .bx,some .di,0,.ds⟩))
    pushLayout (by
      change 4096 ≤ (st.regs .sp-BitVec.ofNat 16 2).toNat
      rw [sp2Nat]
      omega)
  have dataPush : DataBytesLoaded image (gcFresh308After st) := by
    simpa [gcFresh308After,gcFresh308Instruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,storeWord,
      setMemory,pushBefore] using dataPushStore
  have dataMov : DataBytesLoaded image
      (gcFresh310After (gcFresh308After st)) := by
    simpa [DataBytesLoaded,gcFresh310After,gcFresh310Instruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp] using dataPush
  have spMov : (gcFresh310After (gcFresh308After st)).regs .sp = st.regs .sp-2 := by rfl
  have sp4Nat := word_decrement_toNat (st.regs .sp) 4 (by omega)
  have callOffset :
      (gcFresh310After (gcFresh308After st)).regs .sp-2 = st.regs .sp-4 := by
    rw [spMov]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  have callUpper :
      ((gcFresh310After (gcFresh308After st)).regs .sp-2).toNat+1 <
        32768 := by
    rw [callOffset]
    change (st.regs .sp-BitVec.ofNat 16 4).toNat+1 < 32768
    rw [sp4Nat]
    omega
  have ssMov : (gcFresh310After (gcFresh308After st)).segments .ss =
      (0x7c0 : Word) := by
    simpa [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory] using ss
  have dsMov : (gcFresh310After (gcFresh308After st)).segments .ds =
      (0x7c0 : Word) := by
    simpa [gcFresh310After,gcFresh310Instruction,gcFresh308After,
      gcFresh308Instruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
      storeWord,setMemory] using ds
  let callBefore := setReg
    (setIp (gcFresh310After (gcFresh308After st))
      ((gcFresh310After (gcFresh308After st)).ip+3)) .sp
    ((gcFresh310After (gcFresh308After st)).regs .sp-2)
  have callLayout : FullImageDataStackWordLayout callBefore
      ((gcFresh310After (gcFresh308After st)).regs .sp-2) := by
    refine ⟨?_,?_,?_,callUpper⟩
    · simpa [callBefore,setReg,setIp] using dsMov
    · simpa [callBefore,setReg,setIp] using ssMov
    · rw [callOffset]
      change 512 ≤ (st.regs .sp-BitVec.ofNat 16 4).toNat
      rw [sp4Nat]
      omega
  have dataCallStore := dataMov.fullImage_stack_store compiled
    (st := callBefore)
    (offset := (gcFresh310After (gcFresh308After st)).regs .sp-2)
    (value := (gcFresh310After (gcFresh308After st)).ip+3)
    callLayout (by
      rw [callOffset]
      change 4096 ≤ (st.regs .sp-BitVec.ofNat 16 4).toNat
      rw [sp4Nat]
      omega)
  change DataBytesLoaded image (storeWord callBefore .ss
    ((gcFresh310After (gcFresh308After st)).regs .sp-2)
    ((gcFresh310After (gcFresh308After st)).ip+3))
  exact dataCallStore

#print axioms SlispCompiler.Correctness.DataBytesLoaded.fullImage_gcFresh_prefix
end SlispCompiler.Correctness
