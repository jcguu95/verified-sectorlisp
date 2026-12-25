import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullNativeCallFrames
import SlispCompiler.Correctness.NativeLabelProvenance
import SectorLisp.X86.GcStack

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The native CALL changes a DS word only when that word overlaps the saved
return word in SS.  No equality between CS and SS is used. -/
theorem nativeEntryAfterCall_loadWord_frame {image : Image} {before : State}
    {offset : Word}
    (apart : WordApart
      (physical (before.segments .ds) offset)
      (physical (before.segments .ss) (before.regs .sp-2))) :
    loadWord (nativeEntryAfterCall image before) .ds offset =
      loadWord before .ds offset := by
  have framed := read16_frame
    (m := (nativeEntryAfterAx image before).memory)
    (a := physical ((nativeEntryAfterAx image before).segments .ss)
      (before.regs .sp-2))
    (p := physical ((nativeEntryAfterAx image before).segments .ds) offset)
    (v := (nativeEntryAfterAx image before).ip + BitVec.ofNat 16 3)
    (by simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using apart.1)
    (by simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using apart.2.1)
    (by simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using apart.2.2.1)
    (by simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using apart.2.2.2)
  simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
    nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
    LogicCore.execute, FullCore.execute, execute, loadWord, storeWord,
    setMemory, setIp, setReg] using framed

/-- Byte version of the native CALL frame. -/
theorem nativeEntryAfterCall_byte_frame {image : Image} {before : State}
    {point : Address}
    (first : point ≠ physical (before.segments .ss) (before.regs .sp-2))
    (second : point ≠ physical (before.segments .ss) (before.regs .sp-2)+1) :
    (nativeEntryAfterCall image before).memory point = before.memory point := by
  have framed := stack_store_byte_frame
    (st := nativeEntryAfterAx image before)
    (offset := before.regs .sp-2)
    (value := (nativeEntryAfterAx image before).ip + BitVec.ofNat 16 3)
    (p := point)
    (by simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using first)
    (by simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using second)
  simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
    nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
    LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
    setIp, setReg] using framed

/-- The saved native return address is outside every byte represented by the
runtime evaluator and its inclusive spare-name suffix. -/
theorem runtimeSpareRep_nativeEntryAfterCall {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {limit reserve : Nat}
    (represented : RuntimeSpareRep semantic before limit)
    (headroom : RuntimeStackRoom semantic before limit (reserve+2))
    (ds : before.segments .ds = BitVec.ofNat 16 0x07c0)
    (ss : before.segments .ss = BitVec.ofNat 16 0x07c0) :
    RuntimeSpareRep semantic (nativeEntryAfterCall image before) limit := by
  have decrement : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := headroom.lower; omega)
  have stackNat :
      (physical (before.segments .ss) (before.regs .sp-2)).toNat =
        31744 + (before.regs .sp-2).toNat := by
    rw [ss]
    change (physical (0x07c0 : Word) (before.regs .sp-2)).toNat = _
    rw [physical_boot_toNat]
  have stackBus :
      (physical (before.segments .ss) (before.regs .sp-2)).toNat+1 < 1048576 := by
    rw [stackNat, decrement]
    have := headroom.upper
    omega
  have lowWordApart : ∀ offset : Word,
      offset.toNat+1 < (before.regs .sp-2).toNat →
      WordApart (physical (before.segments .ds) offset)
        (physical (before.segments .ss) (before.regs .sp-2)) := by
    intro offset below
    have pointNat : (physical (before.segments .ds) offset).toNat =
        31744+offset.toNat := by
      rw [ds]
      change (physical (0x07c0 : Word) offset).toNat = _
      rw [physical_boot_toNat]
    apply wordApart_of_lt
    · rw [pointNat]
      have := offset.isLt
      omega
    · exact stackBus
    · rw [pointNat, stackNat]
      omega
  have highWordApart : ∀ offset : Word,
      (before.regs .sp-2).toNat+1 < offset.toNat →
      WordApart (physical (before.segments .ds) offset)
        (physical (before.segments .ss) (before.regs .sp-2)) := by
    intro offset above
    have pointNat : (physical (before.segments .ds) offset).toNat =
        31744+offset.toNat := by
      rw [ds]
      change (physical (0x07c0 : Word) offset).toNat = _
      rw [physical_boot_toNat]
    apply wordApart_symm
    apply wordApart_of_lt stackBus
    · rw [pointNat]
      have := offset.isLt
      omega
    · rw [pointNat, stackNat]
      omega
  have lowByte : ∀ offset : Nat, offset < 65536 →
      offset < (before.regs .sp-2).toNat →
      (nativeEntryAfterCall image before).memory
          (physical (before.segments .ds) (BitVec.ofNat 16 offset)) =
        before.memory
          (physical (before.segments .ds) (BitVec.ofNat 16 offset)) := by
    intro offset bound below
    have pointNat : (physical (before.segments .ds)
        (BitVec.ofNat 16 offset)).toNat = 31744+offset := by
      rw [ds]
      change (physical (0x07c0 : Word) (BitVec.ofNat 16 offset)).toNat = _
      rw [physical_boot_toNat]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have nextNat := address_next_toNat stackBus
    apply nativeEntryAfterCall_byte_frame
    · intro equal
      have same := congrArg BitVec.toNat equal
      rw [pointNat, stackNat] at same
      omega
    · intro equal
      have same := congrArg BitVec.toNat equal
      rw [pointNat] at same
      change 31744 + offset =
        (physical (before.segments .ss) (before.regs .sp-2) + (1 : Address)).toNat at same
      rw [nextNat, stackNat] at same
      omega
  have afterSegments : (nativeEntryAfterCall image before).segments = before.segments := by
    simp [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, represented.runtime.evaluation.heap.capacity, ?_,
          represented.runtime.evaluation.heap.domain,
          represented.runtime.evaluation.heap.children, ?_⟩
      · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
          nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
          LogicCore.execute, FullCore.execute, execute, storeWord, setMemory, setIp, setReg]
          using represented.runtime.evaluation.heap.ds
      · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
          nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
          LogicCore.execute, FullCore.execute, execute, storeWord, setMemory, setIp, setReg]
          using represented.runtime.evaluation.heap.frontier
      · intro address car cdr cell
        have addressBound := represented.runtime.evaluation.heap.domain address car cdr cell
        have capacity := represented.runtime.evaluation.heap.capacity
        have firstNat : (encodeCell address).toNat = 32768+4*address :=
          encodeCell_toNat (by omega)
        have secondNat : (encodeCell address+2).toNat = 32770+4*address := by
          simp only [BitVec.toNat_add, show (2 : Word).toNat=2 from by decide]
          rw [firstNat]
          omega
        have stackUpper : (before.regs .sp-2).toNat+1 < 32768 := by
          rw [decrement]
          have := headroom.upper
          omega
        have old := represented.runtime.evaluation.heap.encoded address car cdr cell
        exact ⟨(nativeEntryAfterCall_loadWord_frame
            (highWordApart (encodeCell address) (by rw [firstNat]; omega))).trans old.1,
          (nativeEntryAfterCall_loadWord_frame
            (highWordApart (encodeCell address+2) (by rw [secondNat]; omega))).trans old.2⟩
    · intro symbol car cdr defined
      have old := represented.runtime.evaluation.atomic symbol car cdr defined
      have symbolBound := old.1
      have below := headroom.atomic symbol car cdr defined
      have firstNat : (encodePtr (.atom symbol)).toNat = symbol := by
        simp [encodePtr, BitVec.toNat_ofNat]
        omega
      have secondNat : (encodePtr (.atom symbol)+2).toNat = symbol+2 := by
        simp only [BitVec.toNat_add, show (2 : Word).toNat=2 from by decide]
        rw [firstNat]
        omega
      refine ⟨old.1, old.2.1, ?_⟩
      exact ⟨(nativeEntryAfterCall_loadWord_frame
          (lowWordApart (encodePtr (.atom symbol)) (by
            rw [firstNat, decrement]
            omega))).trans old.2.2.1,
        (nativeEntryAfterCall_loadWord_frame
          (lowWordApart (encodePtr (.atom symbol)+2) (by
            rw [secondNat, decrement]
            omega))).trans old.2.2.2⟩
    · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
        nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
        LogicCore.execute, FullCore.execute, execute, storeWord, setMemory, setIp, setReg]
        using represented.runtime.evaluation.cache
  · apply symbol_scan_frame represented.runtime.symbols
    intro offset bound
    rw [afterSegments]
    have finishLimit : semantic.finish ≤ limit := represented.spare.ordered
    have below : offset < (before.regs .sp-2).toNat := by
      rw [decrement]
      have := headroom.spare
      omega
    have frame := lowByte offset (by
      have := represented.runtime.symbols.bounded
      omega) below
    exact frame
  · refine ⟨represented.spare.ordered, represented.spare.bounded, ?_⟩
    intro offset above belowLimit
    rw [afterSegments]
    have below : offset < (before.regs .sp-2).toNat := by
      rw [decrement]
      have := headroom.spare
      omega
    have frame := lowByte offset (by
      have := represented.spare.bounded
      omega) below
    have old := represented.spare.bytes offset above belowLimit
    exact frame.trans old

/-- Successful full compilation, certified resources and the exact BIOS-loaded
initial representation construct the machine contract at native label 4. -/
theorem fullCompile_fullImageEvalEntry {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    FullImageEvalEntry image input (nativeEntryAfterCall image before)
      resources.limit resources.reserve := by
  have loader := loaderCorrect text image compiled
  have beforeDs : before.segments .ds = BitVec.ofNat 16 0x07c0 := by
    rw [loaded, loader.2.2.1,
      (fullCompile_loaderCertificate compiled).addresses.dataSegment]
  have beforeSs : before.segments .ss = BitVec.ofNat 16 0x07c0 := by
    rw [loaded]
    simp [loadBiosImage, loadImage, setMemory,
      (fullCompile_loaderCertificate compiled).addresses.dataSegment]
  have executable := fullCompile_nativeEntryAfterCall_executableBytes compiled
  have beforeIp : before.ip = BitVec.ofNat 16 image.entry := by
    rw [loaded]
    exact loader.1
  have beforeCs : before.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [loaded]
    exact loader.2.1
  have beforeData : before.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    rw [loaded]
    exact loader.2.2.1
  have beforeEnvironment : before.regs .dx =
      encodePtr image.initialEnvironment := by
    rw [loaded]
    exact loader.2.2.2.2.2.1
  refine ⟨runtimeSpareRep_nativeEntryAfterCall
      (resources.runtimeSpareRep initial) resources.entryHeadroom beforeDs beforeSs,
    resources.nativeEntryAfterCall_room,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loaded] using executable.1
  · simpa [loaded] using executable.2.1
  · simpa [loaded] using executable.2.2
  · exact nativeEntryAfterCall_ip beforeIp
  · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeCs
  · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeData
  · have beforeSegment : before.segments .ss =
        BitVec.ofNat 16 image.layout.segment := by
      rw [loaded]
      simp [loadBiosImage, loadImage, setMemory]
    simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeSegment
  · have beforeSegment : before.segments .es =
        BitVec.ofNat 16 image.layout.segment := by
      rw [loaded]
      simp [loadBiosImage, loadImage, setMemory]
    simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeSegment
  · exact (nativeEntryAfterCall_registers (image := image)
      (machine := before)).2.1
  · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeEnvironment
  · exact (nativeEntryAfterCall_registers (image := image)
      (machine := before)).1
  · simp [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg, loaded, loadBiosImage, loadImage, initialFlags]
  · rw [(nativeEntryAfterCall_registers (image := image)
        (machine := before)).2.2, fullCompile_exit compiled]
    exact nativeEntryAfterCall_returnWord beforeIp
  · rw [initial.frontier]
    exact initial.rootBound
  · rw [initial.frontier]
    exact initial.environmentBound

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.nativeEntryAfterCall_loadWord_frame
#print axioms SlispCompiler.Correctness.nativeEntryAfterCall_byte_frame
#print axioms SlispCompiler.Correctness.runtimeSpareRep_nativeEntryAfterCall
#print axioms SlispCompiler.Correctness.fullCompile_fullImageEvalEntry
