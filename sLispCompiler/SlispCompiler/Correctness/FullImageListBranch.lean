import SlispCompiler.Correctness.FullImageListCompare
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual GetList closing branch, aided by Muse Spark and Codex. -/
theorem buildRuntime_listBranch_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 293 ≤ index) (upper : index < 295) :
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

theorem fullCompile_listBranch_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 293 2 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_listBranch_value built
    (index := 293+i) (by omega) (by omega)
  have listSelected : runtime.toList[293+i]? =
      some (binaryByte (293+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (293+i),293+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (293+i) (BitVec.ofNat 8 (binaryByte (293+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


def fullImageListBranched (before : State) : State :=
  RuntimeCore.execute false (.base (.base (.core (.branch .equal 76)))) 2 before

private theorem branch_frame (before : State) :
    (fullImageListBranched before).memory=before.memory ∧
    (fullImageListBranched before).segments=before.segments ∧
    (fullImageListBranched before).regs=before.regs ∧
    (fullImageListBranched before).flags=before.flags := by
  by_cases taken : before.flags.zero=true <;>
    simp [fullImageListBranched,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,setIp,taken]

/-- Genuine293 JE76 reaches original NIL371 or object CALL295. It is decoded
from the compiler's live patched runtime and retains every register/resource. -/
theorem fullCompile_list_branch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (entry : before.ip=293) :
    RuntimeCore.Step before (fullImageListBranched before) ∧
    SectorLisp.X86.BiosExecution 1 before (fullImageListBranched before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageListBranched before) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageListBranched before) world cursor ∧
    (fullImageListBranched before).ip=(if before.flags.zero=true then 371 else 295) ∧
    (fullImageListBranched before).memory=before.memory ∧
    (fullImageListBranched before).segments=before.segments ∧
    (fullImageListBranched before).regs=before.regs ∧
    (fullImageListBranched before).flags=before.flags := by
  have window := fullCompile_listBranch_originalWindow compiled pre.runtimeWrites
  have consumed := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry
    (by decide) (by rw [Binary.size];decide)
  have literal : (List.range 2).map (fun i => binaryByte (293+i)) = [0x74,0x4c] := by decide
  rw [literal] at consumed
  have decoded : RuntimeCore.decode ([0x74,0x4c]++(fetch before).drop 2) =
      some (.base (.base (.core (.branch .equal 76))),2) := by rfl
  rw [←consumed,List.take_append_drop] at decoded
  have step : RuntimeCore.Step before (fullImageListBranched before) := by
    refine ⟨false,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,fullImageListBranched]
  have frame := branch_frame before
  have post := pre.scratch_readonly compiled frame.1 frame.2.1 (congrFun frame.2.2.1 .cx)
    (congrFun frame.2.2.1 .bp) (congrFun frame.2.2.1 .sp) (congrFun frame.2.2.1 .bx)
    (congrArg Flags.direction frame.2.2.2)
  have ip : (fullImageListBranched before).ip=(if before.flags.zero=true then 371 else 295) := by
    by_cases taken : before.flags.zero=true <;>
      simp [fullImageListBranched,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,conditionHolds,setIp,taken,entry]
  exact ⟨step,bios_execution_base_steps (.succ step (.zero _)) world,post,keyboard.memory_frame frame.1,
    ip,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildRuntime_listBranch_value
#print axioms SlispCompiler.Correctness.fullCompile_listBranch_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_list_branch
