import SlispCompiler.Correctness.FullImageGetTokenSourceCharacter
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original runtime READ comparison, aided by Muse Spark and Codex. -/
theorem buildRuntime_readCompare_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 185 ≤ index) (upper : index < 187) :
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

theorem fullCompile_readCompare_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 185 2 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_readCompare_value built
    (index := 185+i) (by omega) (by omega)
  have listSelected : runtime.toList[185+i]? =
      some (binaryByte (185+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (185+i),185+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (185+i) (BitVec.ofNat 8 (binaryByte (185+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


def fullImageReadCompared (before : State) : State :=
  RuntimeCore.execute false (.base (.base (.core (.aluByte .cmp .al (.immediate 40))))) 2 before

/-- Real original185 CMP AL,40, with compiler patch provenance and current
full-resource memory. It preserves every register and carries the queue. -/
theorem fullCompile_read_compare {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (entry : before.ip=185) :
    RuntimeCore.Step before (fullImageReadCompared before) ∧
    SectorLisp.X86.BiosExecution 1 before (fullImageReadCompared before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageReadCompared before) limit reserve ∧
    FullImageKeyboardEnvironment (fullImageReadCompared before) world cursor ∧
    (fullImageReadCompared before).ip=187 ∧
    ((fullImageReadCompared before).flags.zero=true ↔ readByteReg before .al=40) ∧
    (fullImageReadCompared before).memory=before.memory ∧
    (fullImageReadCompared before).segments=before.segments ∧
    (fullImageReadCompared before).regs=before.regs := by
  have window := fullCompile_readCompare_originalWindow compiled pre.runtimeWrites
  have consumed := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry
    (by decide) (by rw [Binary.size];decide)
  have literal : (List.range 2).map (fun i => binaryByte (185+i)) = [0x3c,0x28] := by decide
  rw [literal] at consumed
  have decoded : RuntimeCore.decode ([0x3c,0x28]++(fetch before).drop 2) =
      some (.base (.base (.core (.aluByte .cmp .al (.immediate 40)))),2) := by rfl
  rw [←consumed,List.take_append_drop] at decoded
  have step : RuntimeCore.Step before (fullImageReadCompared before) := by
    refine ⟨false,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,fullImageReadCompared]
  have memory : (fullImageReadCompared before).memory=before.memory := rfl
  have segments : (fullImageReadCompared before).segments=before.segments := rfl
  have regs : (fullImageReadCompared before).regs=before.regs := rfl
  have direction : (fullImageReadCompared before).flags.direction=before.flags.direction := rfl
  have post := pre.scratch_readonly compiled memory segments (congrFun regs .cx)
    (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) direction
  have ip : (fullImageReadCompared before).ip=187 := by change before.ip+2=187;rw [entry];rfl
  have zero : (fullImageReadCompared before).flags.zero=true ↔ readByteReg before .al=40 := by
    change (byteAluFlags .cmp (readByteReg before .al) 40 before.flags).zero=true ↔ _
    exact token_byte_cmp_zero _ _ _
  exact ⟨step,bios_execution_base_steps (.succ step (.zero _)) world,post,keyboard.memory_frame memory,
    ip,zero,memory,segments,regs⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildRuntime_readCompare_value
#print axioms SlispCompiler.Correctness.fullCompile_readCompare_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_read_compare
