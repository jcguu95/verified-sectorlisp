import SlispCompiler.Correctness.FullImageReaderConsAllocationEntry
import SlispCompiler.Correctness.FullImageLiteralRuntimeSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real relocated allocation actions from the current full code image.
   No DX role, unchanged initial data image or successful allocation premise.
   Aided by Muse Spark and Codex. -/
def fullImageReaderConsAllocated (before : State) (target : Nat) : State :=
  RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3 (cons3 before)
private theorem reader_cons_base_step {before : State} {instruction : RuntimeCore.Instruction} {length : Nat}
    (decoded : RuntimeCore.decode (fetch before)=some (instruction,length)) :
    RuntimeCore.Step before (RuntimeCore.execute false instruction length before) := by
  refine ⟨false,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,decoded]

/-- XCHGDI,CX and both genuine MOV stores execute before the relocated jump
back to246. Code/runtime are reconstructed after each actual store. -/
theorem fullCompile_reader_cons_allocation_steps {text : String} {image : Image} {before : State}
    {target : Nat} {world : BiosWorld} (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before) (runtime : RuntimePatchesLoaded image before)
    (cs : before.segments .cs=BitVec.ofNat 16 image.executionSegment) (ds : before.segments .ds=0x7c0)
    (found : lookupLabel image.labels 6=.ok target) (entry : before.ip=BitVec.ofNat 16 (target+24)) :
    RuntimeCore.Steps 4 before (fullImageReaderConsAllocated before target) ∧
      SectorLisp.X86.BiosExecution 4 before (fullImageReaderConsAllocated before target) world world [] ∧
      (fullImageReaderConsAllocated before target).ip=246 ∧
      (fullImageReaderConsAllocated before target).memory=(cons3 before).memory ∧
      (fullImageReaderConsAllocated before target).regs=(cons3 before).regs ∧
      (fullImageReaderConsAllocated before target).segments=before.segments ∧
      (fullImageReaderConsAllocated before target).flags=before.flags ∧
      RuntimePatchesLoaded image (fullImageReaderConsAllocated before target) ∧
      CodeBytesLoaded image (fullImageReaderConsAllocated before target) := by
  obtain ⟨loaded,bound⟩ := fullCompile_reader_cons_allocation_loaded compiled code found
  have guardSize : (Full.stackGuard.map Asm.size).sum=12 := by decide
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have fetched := fetch_nativeCons_allocationXchg loaded cs (by simpa [guardSize,Nat.add_assoc] using entry)
  have decoded := nativeCons_allocationXchg_decode ((fetch before).drop 2)
  rw [←fetched,List.take_append_drop] at decoded
  have first : RuntimeCore.Step before (cons1 before) := reader_cons_base_step (architecture_base_decode_runtime decoded)
  have loaded1 : NativeConsAllocationLoaded image (cons1 before) target := loaded.memory_frame (after := cons1 before) rfl
  have cs1 : (cons1 before).segments .cs=BitVec.ofNat 16 image.executionSegment := cs
  have ds1 : (cons1 before).segments .ds=0x7c0 := ds
  have ip1 : (cons1 before).ip=BitVec.ofNat 16 (target+26) := by
    change before.ip+2= _;rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+24) 2
  have fetch1 := fetch_nativeCons_allocationFirstStore loaded1 cs1 (by simpa [guardSize,Nat.add_assoc] using ip1)
  have decode1 := nativeCons_allocationFirstStore_decode ((fetch (cons1 before)).drop 2)
  rw [←fetch1,List.take_append_drop] at decode1
  have second : RuntimeCore.Step (cons1 before) (cons2 before) := reader_cons_base_step (architecture_base_decode_runtime decode1)
  have mem2 : (cons2 before).memory=write16 (cons1 before).memory
      (physical ((cons1 before).segments .ds) ((cons1 before).regs .di)) ((cons1 before).regs .cx) :=
    nativeCons_allocationFirstStore_memory (cons1 before)
  have loaded2 : NativeConsAllocationLoaded image (cons2 before) target :=
    loaded1.data_word_frame addresses.executionSegment ds1 (by simpa [guardSize,Nat.add_assoc] using bound) mem2
  have cs2 : (cons2 before).segments .cs=BitVec.ofNat 16 image.executionSegment := cs
  have ds2 : (cons2 before).segments .ds=0x7c0 := ds
  have runtime1 : RuntimePatchesLoaded image (cons1 before) := runtime
  have runtime2 := runtime1.data_word_frame (after := cons2 before) addresses ds1 mem2
  have code1 : CodeBytesLoaded image (cons1 before) := code
  have code2 := code1.fullImage_data_word_frame (after := cons2 before) addresses ds1 mem2
  have ip2 : (cons2 before).ip=BitVec.ofNat 16 (target+28) := by
    change (cons1 before).ip+2=_;rw [ip1]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+26) 2
  have fetch2 := fetch_nativeCons_allocationSecondStore loaded2 cs2 (by simpa [guardSize,Nat.add_assoc] using ip2)
  have decode2 := nativeCons_allocationSecondStore_decode ((fetch (cons2 before)).drop 2)
  rw [←fetch2,List.take_append_drop] at decode2
  have third : RuntimeCore.Step (cons2 before) (cons3 before) := reader_cons_base_step (architecture_base_decode_runtime decode2)
  have mem3 : (cons3 before).memory=write16 (cons2 before).memory
      (physical ((cons2 before).segments .ds) ((cons2 before).regs .bx+(cons2 before).regs .di)) ((cons2 before).regs .ax) :=
    nativeCons_allocationSecondStore_memory (cons2 before)
  have loaded3 : NativeConsAllocationLoaded image (cons3 before) target :=
    loaded2.data_word_frame addresses.executionSegment ds2 (by simpa [guardSize,Nat.add_assoc] using bound) mem3
  have cs3 : (cons3 before).segments .cs=BitVec.ofNat 16 image.executionSegment := cs
  have runtime3 := runtime2.data_word_frame (after := cons3 before) addresses ds2 mem3
  have code3 := code2.fullImage_data_word_frame (after := cons3 before) addresses ds2 mem3
  have ip3 : (cons3 before).ip=BitVec.ofNat 16 (target+30) := by
    change (cons2 before).ip+2=_;rw [ip2]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+28) 2
  have fetch3 := fetch_nativeCons_allocationJump loaded3 cs3 (by simpa [guardSize,Nat.add_assoc] using ip3)
  have decode3 := nativeCons_allocationJump_decode target ((fetch (cons3 before)).drop 3)
  rw [←fetch3,List.take_append_drop] at decode3
  have fourth : RuntimeCore.Step (cons3 before) (fullImageReaderConsAllocated before target) :=
    reader_cons_base_step (architecture_base_decode_runtime decode3)
  have run : RuntimeCore.Steps 4 before (fullImageReaderConsAllocated before target) :=
    .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  have ip := nativeCons_allocationJump_ip (machine := cons3 before)
    (by simpa [guardSize,Nat.add_assoc] using bound) (by simpa [guardSize,Nat.add_assoc] using ip3)
  exact ⟨run,bios_execution_base_steps run world,ip,rfl,rfl,rfl,rfl,runtime3,code3⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_allocation_steps
