import SlispCompiler.Correctness.FullImageReadListTokenEntry
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original runtime GetList closing comparison, aided by Muse Spark and Codex. -/
theorem buildRuntime_listCompare_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 291 ≤ index) (upper : index < 293) :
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

theorem fullCompile_listCompare_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 291 2 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_listCompare_value built
    (index := 291+i) (by omega) (by omega)
  have listSelected : runtime.toList[291+i]? =
      some (binaryByte (291+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (291+i),291+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (291+i) (BitVec.ofNat 8 (binaryByte (291+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


def fullImageListCompared (before : State) : State :=
  RuntimeCore.execute false (.base (.base (.core (.aluByte .cmp .al (.immediate 41))))) 2 before

/-- Real original291 CMP AL,41, with compiler patch provenance and current
full-resource memory. It preserves every register and carries the queue. -/
theorem fullCompile_list_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (entry : before.ip=291) :
    RuntimeCore.Step before (fullImageListCompared before) ∧
    SectorLisp.X86.BiosExecution 1 before (fullImageListCompared before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageListCompared before) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageListCompared before) world cursor ∧
    (fullImageListCompared before).ip=293 ∧
    ((fullImageListCompared before).flags.zero=true ↔ readByteReg before .al=41) ∧
    (fullImageListCompared before).memory=before.memory ∧
    (fullImageListCompared before).segments=before.segments ∧
    (fullImageListCompared before).regs=before.regs := by
  have window := fullCompile_listCompare_originalWindow compiled pre.runtimeWrites
  have consumed := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry
    (by decide) (by rw [Binary.size];decide)
  have literal : (List.range 2).map (fun i => binaryByte (291+i)) = [0x3c,0x29] := by decide
  rw [literal] at consumed
  have decoded : RuntimeCore.decode ([0x3c,0x29]++(fetch before).drop 2) =
      some (.base (.base (.core (.aluByte .cmp .al (.immediate 41)))),2) := by rfl
  rw [←consumed,List.take_append_drop] at decoded
  have step : RuntimeCore.Step before (fullImageListCompared before) := by
    refine ⟨false,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,fullImageListCompared]
  have memory : (fullImageListCompared before).memory=before.memory := rfl
  have segments : (fullImageListCompared before).segments=before.segments := rfl
  have regs : (fullImageListCompared before).regs=before.regs := rfl
  have direction : (fullImageListCompared before).flags.direction=before.flags.direction := rfl
  have post := pre.scratch_readonly compiled memory segments (congrFun regs .cx)
    (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) direction
  have ip : (fullImageListCompared before).ip=293 := by change before.ip+2=293;rw [entry];rfl
  have zero : (fullImageListCompared before).flags.zero=true ↔ readByteReg before .al=41 := by
    change (byteAluFlags .cmp (readByteReg before .al) 41 before.flags).zero=true ↔ _
    exact token_byte_cmp_zero _ _ _
  exact ⟨step,bios_execution_base_steps (.succ step (.zero _)) world,post,keyboard.memory_frame memory,
    ip,zero,memory,segments,regs⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildRuntime_listCompare_value
#print axioms SlispCompiler.Correctness.fullCompile_listCompare_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_list_compare
