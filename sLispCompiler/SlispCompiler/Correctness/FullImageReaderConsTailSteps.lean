import SlispCompiler.Correctness.FullImageReaderConsAllocationSteps
import SlispCompiler.Correctness.FullRuntimeOriginalWindow
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Current raw246/249/250 after real relocated field stores.
   Aided by Muse Spark and Codex. -/
private theorem reader_tail_base_step {before : State} {instruction : RuntimeCore.Instruction} {length : Nat}
    (decoded : RuntimeCore.decode (fetch before)=some (instruction,length)) :
    RuntimeCore.Step before (RuntimeCore.execute false instruction length before) := by
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

theorem fullCompile_reader_cons_tail_steps {text : String} {image : Image} {before : State} {world : BiosWorld}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before)
    (cs : before.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : before.ip=246) :
    RuntimeCore.Steps 3 before (consTail250After (consTail249After (consTail246After before))) ∧
      SectorLisp.X86.BiosExecution 3 before (consTail250After (consTail249After (consTail246After before))) world world [] := by
  have decoded := fullCompile_consTail_decode_246 compiled runtime cs entry
  have firstDecoded : RuntimeCore.decode (fetch before)=some (consTail246Instruction,3) := by
    unfold RuntimeCore.decode LogicCore.decode FullCore.decode consTail246Instruction
    rw [decoded]
  have first : RuntimeCore.Step before (consTail246After before) := reader_tail_base_step firstDecoded
  have frame1 := consTail246After_frame before
  have window := fullCompile_consTail_originalWindow compiled runtime
  have window1 := consTail_originalWindow_after246 window
  have cs1 : (consTail246After before).segments .cs=BitVec.ofNat 16 image.executionSegment :=
    (congrFun frame1.2.2.2.1 .cs).trans cs
  have ip1 := consTail246After_ip entry
  have decoded1 := runtimeOriginalWindow_consTail_decode_249 window1 cs1 ip1
  have secondDecoded : RuntimeCore.decode (fetch (consTail246After before))=some (consTail249Instruction,1) := by
    unfold RuntimeCore.decode LogicCore.decode FullCore.decode consTail249Instruction
    rw [decoded1]
  have second : RuntimeCore.Step (consTail246After before) (consTail249After (consTail246After before)) :=
    reader_tail_base_step secondDecoded
  have frame2 := consTail249After_frame (consTail246After before)
  have window2 := consTail_originalWindow_after249 window1
  have cs2 : (consTail249After (consTail246After before)).segments .cs=BitVec.ofNat 16 image.executionSegment :=
    (congrFun frame2.2.2.2.2.1 .cs).trans cs1
  have ip2 := consTail249After_ip ip1
  have decoded2 := runtimeOriginalWindow_consTail_decode_250 window2 cs2 ip2
  have lastDecoded : RuntimeCore.decode (fetch (consTail249After (consTail246After before)))=
      some (consTail250Instruction,1) := by
    unfold RuntimeCore.decode LogicCore.decode FullCore.decode consTail250Instruction
    rw [decoded2]
  have last : RuntimeCore.Step (consTail249After (consTail246After before))
      (consTail250After (consTail249After (consTail246After before))) := reader_tail_base_step lastDecoded
  have run : RuntimeCore.Steps 3 before (consTail250After (consTail249After (consTail246After before))) :=
    .succ first (.succ second (.succ last (.zero _)))
  exact ⟨run,bios_execution_base_steps run world⟩

def fullImageReaderConsReturned (before : State) (target : Nat) : State :=
  consTail250After (consTail249After (consTail246After (fullImageReaderConsAllocated before target)))

/-- The extra relocated jump affects only an IP discarded by actual RET.
The full final machine, rather than only its AX, is canonical source Cons. -/
theorem fullImage_reader_cons_returned_eq (before : State) (target : Nat) :
    fullImageReaderConsReturned before target=cons6 before := by
  have erase (machine : State) (address : Word) :
      consTail250After (consTail249After (consTail246After (setIp machine address))) =
        consTail250After (consTail249After (consTail246After machine)) := by rfl
  have allocated : fullImageReaderConsAllocated before target =
      setIp (cons3 before) (fullImageReaderConsAllocated before target).ip := by rfl
  unfold fullImageReaderConsReturned
  rw [allocated,erase]
  exact consTail246_249_250_eq_cons6 before

/-- Genuine relocated allocation4 plus runtime tail3, with no successful
callee/history, old code segment or local-environment DX premise. -/
theorem fullCompile_reader_cons_seven_steps {text : String} {image : Image} {before : State}
    {target : Nat} {world : BiosWorld} (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before) (runtime : RuntimePatchesLoaded image before)
    (cs : before.segments .cs=BitVec.ofNat 16 image.executionSegment) (ds : before.segments .ds=0x7c0)
    (found : lookupLabel image.labels 6=.ok target) (entry : before.ip=BitVec.ofNat 16 (target+24)) :
    SectorLisp.X86.BiosExecution 7 before (cons6 before) world world [] := by
  obtain ⟨_,allocation,ip,_,_,segments,_,lastRuntime,_⟩ :=
    fullCompile_reader_cons_allocation_steps (world := world) compiled code runtime cs ds found entry
  have lastCs : (fullImageReaderConsAllocated before target).segments .cs=BitVec.ofNat 16 image.executionSegment :=
    (congrFun segments .cs).trans cs
  have tail := (fullCompile_reader_cons_tail_steps (world := world) compiled lastRuntime lastCs ip).2
  have run := bios_execution_append allocation tail
  change SectorLisp.X86.BiosExecution 7 before (fullImageReaderConsReturned before target) world world [] at run
  rw [fullImage_reader_cons_returned_eq] at run
  exact run
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_tail_steps
#print axioms SlispCompiler.Correctness.fullImage_reader_cons_returned_eq
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_seven_steps
