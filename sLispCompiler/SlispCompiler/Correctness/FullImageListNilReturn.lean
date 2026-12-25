import SlispCompiler.Correctness.FullImageListSourceDispatch
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual full-image GetList NIL return; aided by Muse Spark and Codex. -/
theorem buildRuntime_listNil_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 371 ≤ index) (upper : index < 374) :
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

theorem fullCompile_listNil_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 371 3 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_listNil_value built
    (index := 371+i) (by omega) (by omega)
  have listSelected : runtime.toList[371+i]? =
      some (binaryByte (371+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (371+i),371+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (371+i) (BitVec.ofNat 8 (binaryByte (371+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


def fullImageListNilValue (before : State) : State :=
  RuntimeCore.execute false (.base (.xorWord .ax .ax)) 2 before

def fullImageListNilReturned (before : State) : State :=
  RuntimeCore.execute false (.base (.base (.core .ret))) 1 (fullImageListNilValue before)

private theorem nil_value_register (before : State) (reg : Reg) (different : reg≠.ax) :
    (fullImageListNilValue before).regs reg=before.regs reg := by
  simp [fullImageListNilValue,RuntimeCore.execute,LogicCore.execute,wordXorData,setReg,setIp,setFlags,different]

/-- Real shared371 XOR AX,AX and373 RET produce NIL and return through
current SS:SP. Full resources gain the actual two-byte RET release; all caller
RAM and non-result/non-stack registers survive. No result/return word assumed. -/
theorem fullCompile_list_nil_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor) (entry : before.ip=371)
    (upper : (before.regs .sp).toNat+3<32768) :
    SectorLisp.X86.BiosExecution 2 before (fullImageListNilReturned before) world world [] ∧
    FullImageExecutionPre image semantic (fullImageListNilReturned before) limit (reserve+2) ∧
    FullImageKeyboardEnvironment (fullImageListNilReturned before) world cursor ∧
    (fullImageListNilReturned before).ip=loadWord before .ss (before.regs .sp) ∧
    (fullImageListNilReturned before).regs .sp=before.regs .sp+2 ∧
    (fullImageListNilReturned before).regs .ax=encodePtr (.atom 0) ∧
    (fullImageListNilReturned before).memory=before.memory ∧ (fullImageListNilReturned before).segments=before.segments ∧
    (∀ reg,reg≠.ax → reg≠.sp → (fullImageListNilReturned before).regs reg=before.regs reg) ∧
    (∀ offset : Word,loadWord (fullImageListNilReturned before) .ss offset=loadWord before .ss offset) := by
  have window := fullCompile_listNil_originalWindow compiled pre.runtimeWrites
  have consumed := fetch_runtimeOriginalWindow_prefix window pre.codeSegment entry
    (by decide) (by rw [Binary.size];decide)
  have literal : (List.range 3).map (fun i => binaryByte (371+i))=[0x31,0xc0,0xc3] := by decide
  rw [literal] at consumed
  have firstPrefix := congrArg (List.take 2) consumed
  have firstBytes : (fetch before).take 2=[0x31,0xc0] := by simpa [List.take_take] using firstPrefix
  have decoded : RuntimeCore.decode ([0x31,0xc0]++(fetch before).drop 2)=some (.base (.xorWord .ax .ax),2) := by rfl
  rw [←firstBytes,List.take_append_drop] at decoded
  have first : RuntimeCore.Step before (fullImageListNilValue before) := by
    refine ⟨false,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,fullImageListNilValue]
  let middle := fullImageListNilValue before
  have middleMemory : middle.memory=before.memory := rfl
  have middleSegments : middle.segments=before.segments := rfl
  have middleDirection : middle.flags.direction=before.flags.direction := rfl
  have middleSp : middle.regs .sp=before.regs .sp := nil_value_register before .sp (by decide)
  have middlePre := pre.scratch_readonly (out := middle) compiled middleMemory middleSegments
    (nil_value_register before .cx (by decide)) (nil_value_register before .bp (by decide)) middleSp
    (nil_value_register before .bx (by decide)) middleDirection
  have middleIp : middle.ip=373 := by change before.ip+2=373;rw [entry];rfl
  have retWindow : RuntimeOriginalWindowLoaded image middle 373 1 := by
    intro i inside
    have byte := fullCompile_listNil_originalWindow compiled middlePre.runtimeWrites (i+2) (by omega)
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using byte
  have retBytes := fetch_runtimeOriginalWindow_prefix retWindow middlePre.codeSegment middleIp
    (by decide) (by rw [Binary.size];decide)
  have retLiteral : (List.range 1).map (fun i => binaryByte (373+i))=[0xc3] := by decide
  rw [retLiteral] at retBytes
  have retDecoded : RuntimeCore.decode ([0xc3]++(fetch middle).drop 1)=some (.base (.base (.core .ret)),1) := by rfl
  rw [←retBytes,List.take_append_drop] at retDecoded
  let out := fullImageListNilReturned before
  have last : RuntimeCore.Step middle out := by
    refine ⟨false,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,retDecoded,out,fullImageListNilReturned,middle]
  have memory : out.memory=before.memory := rfl
  have segments : out.segments=before.segments := rfl
  have regs (reg : Reg) (notAx : reg≠.ax) (notSp : reg≠.sp) : out.regs reg=before.regs reg := by
    simp [out,fullImageListNilReturned,fullImageListNilValue,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,wordXorData,setReg,setIp,setFlags,notAx,notSp]
  have stack : out.regs .sp=before.regs .sp+2 := by
    change middle.regs .sp+2=_
    rw [middleSp]
  have direction : out.flags.direction=before.flags.direction := rfl
  have outPre := pre.echo_return_control compiled memory segments (regs .cx (by decide) (by decide))
    (regs .bp (by decide) (by decide)) (regs .bx (by decide) (by decide)) stack upper direction
  have ip : out.ip=loadWord before .ss (before.regs .sp) := by
    change loadWord middle .ss (middle.regs .sp)=_
    rw [middleSp]
    simp only [loadWord,middleMemory,middleSegments]
  have result : out.regs .ax=encodePtr (.atom 0) := by
    simp [out,fullImageListNilReturned,fullImageListNilValue,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,wordXorData,setReg,setIp,setFlags,encodePtr]
  exact ⟨bios_execution_base_steps (.succ first (.succ last (.zero _))) world,outPre,
    keyboard.memory_frame memory,ip,stack,result,memory,segments,regs,
    by intro offset;change read16 out.memory (physical (out.segments .ss) offset)=_;rw [memory,segments];rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildRuntime_listNil_value
#print axioms SlispCompiler.Correctness.fullCompile_listNil_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_list_nil_return
