import SlispCompiler.Correctness.FullImageCallPre
import SlispCompiler.Correctness.FullCompileLoaderCertificate
import SectorLisp.X86.LoadedCode

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A bounded runtime interval still contains the original pinned binary
bytes.  This is intentionally local and does not imply global `CodeLoaded`. -/
def RuntimeOriginalWindowLoaded (image : Image) (machine : State)
    (start count : Nat) : Prop :=
  ∀ i, i < count →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (start+i))) =
        BitVec.ofNat 8 (binaryByte (start+i))

/-- All seven full-image patches leave the old Cons tail interval 246…251
untouched. -/
theorem buildRuntime_consTail_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 246 ≤ index) (upper : index < 252) :
    runtime[index]? = (Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_consTail_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 246 ≤ index) (upper : index < 252) :
    runtime[index]? = some (binaryByte index) := by
  rw [buildRuntime_consTail_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte, selected]

/-- Successful full compilation and its actual loaded runtime expose the
complete original Cons tail window, without claiming untouched bytes at any
patched entry. -/
theorem fullCompile_consTail_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 246 6 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 246 ≤ 246+i ∧ 246+i < 252 := by omega
  have selected := buildRuntime_consTail_value built indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[246+i]? = some (binaryByte (246+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (246+i),246+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (246+i,BitVec.ofNat 8 (binaryByte (246+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(binaryByte (246+i),246+i),zipped,rfl⟩
  exact loaded (246+i) (BitVec.ofNat 8 (binaryByte (246+i))) member

theorem fullCompile_loadBiosImage_consTail_originalWindow {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    RuntimeOriginalWindowLoaded image (loadBiosImage image) 246 6 := by
  have loader := loaderCorrect text image compiled
  exact fullCompile_consTail_originalWindow compiled
    loader.2.2.2.2.2.2.2.1

theorem FullImageCallPre.consTail_originalWindow {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic machine limit reserve environment) :
    RuntimeOriginalWindowLoaded image machine 246 6 :=
  fullCompile_consTail_originalWindow compiled pre.runtimeWrites

/-- A local byte window gives the exact prefix consumed by a fetch at its
start.  The count is capped by the architectural six-byte fetch width. -/
theorem fetch_runtimeOriginalWindow_prefix {image : Image} {machine : State}
    {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image machine start count)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 start)
    (countBound : count ≤ 6)
    (binaryBound : start+count ≤ Binary.bytes.length) :
    (fetch machine).take count =
      (List.range count).map (fun i => binaryByte (start+i)) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take count = List.range count := by
    rw [List.take_range]
    simp [Nat.min_eq_left countBound]
  rw [range]
  apply List.map_congr_left
  intro i member
  have inside := List.mem_range.mp member
  have address : machine.ip + BitVec.ofNat 16 i =
      BitVec.ofNat 16 (start+i) := by
    rw [ip]
    exact BitVec.ofNat_add_ofNat start i
  rw [cs,address,loaded i inside]
  simp only [BitVec.toNat_ofNat]
  have binaryIndex : start+i < Binary.bytes.length := by omega
  have selected := List.getElem?_eq_getElem binaryIndex
  have valueRange := Binary.byte_range Binary.bytes[start+i]
    (List.getElem_mem binaryIndex)
  rw [Nat.mod_eq_of_lt (by simpa [binaryByte,selected] using valueRange)]

theorem fullCompile_consTail_fetch {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 246) :
    fetch machine = (List.range 6).map (fun i => binaryByte (246+i)) := by
  have fetched := fetch_runtimeOriginalWindow_prefix
    (fullCompile_consTail_originalWindow compiled loaded) cs ip
    (by decide) (by rw [Binary.size]; decide)
  have complete : (fetch machine).take 6 = fetch machine := by
    apply List.take_of_length_le
    simp [fetch]
  rw [complete] at fetched
  exact fetched

/-- The first reusable old-Cons tail instruction decodes from actual loaded
full-image memory at offset 246. -/
theorem fullCompile_consTail_decode_246 {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 246) :
    SectorLisp.X86.decode (fetch machine) =
      some (.lea .cx ⟨some .di, none, 4, .ds⟩,3) := by
  rw [fullCompile_consTail_fetch compiled loaded cs ip]
  exact cons_window_3

def consTail246Instruction : RuntimeCore.Instruction :=
  .base (.base (.core (.lea .cx ⟨some .di, none, 4, .ds⟩)))

def consTail246After (machine : State) : State :=
  RuntimeCore.execute false consTail246Instruction 3 machine

theorem fullCompile_consTail_step_246 {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 246) :
    ArchitectureCore.Step machine (consTail246After machine) := by
  have core := fullCompile_consTail_decode_246 compiled loaded cs ip
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base consTail246Instruction,3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode consTail246Instruction
    rw [core]
  exact ⟨.base consTail246Instruction,3,decoded,
    .base false consTail246Instruction 3 machine⟩

/-- LEA at 246 changes only CX and IP. -/
theorem consTail246After_frame (machine : State) :
    (consTail246After machine).ip = machine.ip+3 ∧
    (consTail246After machine).regs .cx = machine.regs .di+4 ∧
    (consTail246After machine).memory = machine.memory ∧
    (consTail246After machine).segments = machine.segments ∧
    (consTail246After machine).flags = machine.flags := by
  simp [consTail246After,consTail246Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg,
    effectiveOffset]

theorem consTail246After_reg_frame (machine : State) (reg : Reg)
    (different : reg ≠ .cx) :
    (consTail246After machine).regs reg = machine.regs reg := by
  simp [consTail246After,consTail246Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg,
    effectiveOffset,different]

theorem consTail246After_ip {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 246) :
    (consTail246After machine).ip = BitVec.ofNat 16 249 := by
  rw [(consTail246After_frame machine).1,ip]
  decide

/-- A suffix of a certified local window is still certified, without any
global runtime-code claim. -/
theorem RuntimeOriginalWindowLoaded.subwindow {image : Image} {machine : State}
    {start count skip kept : Nat}
    (loaded : RuntimeOriginalWindowLoaded image machine start count)
    (inside : skip+kept ≤ count) :
    RuntimeOriginalWindowLoaded image machine (start+skip) kept := by
  intro i bound
  simpa [Nat.add_assoc] using loaded (skip+i) (by omega)

theorem runtimeOriginalWindow_consTail_decode_249 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 246 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 249) :
    SectorLisp.X86.decode (fetch machine) = some (.xchgReg .ax .di,1) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 3) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (249+i)) = [0x97] := by
    decide
  rw [bytes] at head
  have decoded : SectorLisp.X86.decode ([0x97] ++ (fetch machine).drop 1) =
      some (.xchgReg .ax .di,1) := by rfl
  rw [← head,List.take_append_drop] at decoded
  exact decoded

def consTail249Instruction : RuntimeCore.Instruction :=
  .base (.base (.core (.xchgReg .ax .di)))

def consTail249After (machine : State) : State :=
  RuntimeCore.execute false consTail249Instruction 1 machine

theorem runtimeOriginalWindow_consTail_step_249 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 246 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 249) :
    ArchitectureCore.Step machine (consTail249After machine) := by
  have core := runtimeOriginalWindow_consTail_decode_249 loaded cs ip
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base consTail249Instruction,1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode consTail249Instruction
    rw [core]
  exact ⟨.base consTail249Instruction,1,decoded,
    .base false consTail249Instruction 1 machine⟩

/-- XCHG at 249 exchanges AX/DI and changes only those registers and IP. -/
theorem consTail249After_frame (machine : State) :
    (consTail249After machine).ip = machine.ip+1 ∧
    (consTail249After machine).regs .ax = machine.regs .di ∧
    (consTail249After machine).regs .di = machine.regs .ax ∧
    (consTail249After machine).memory = machine.memory ∧
    (consTail249After machine).segments = machine.segments ∧
    (consTail249After machine).flags = machine.flags := by
  simp [consTail249After,consTail249Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg]

theorem consTail249After_reg_frame (machine : State) (reg : Reg)
    (notAx : reg ≠ .ax) (notDi : reg ≠ .di) :
    (consTail249After machine).regs reg = machine.regs reg := by
  simp [consTail249After,consTail249Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg,
    notAx,notDi]

theorem consTail249After_ip {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 249) :
    (consTail249After machine).ip = BitVec.ofNat 16 250 := by
  rw [(consTail249After_frame machine).1,ip]
  decide

theorem runtimeOriginalWindow_consTail_decode_250 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 246 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 250) :
    SectorLisp.X86.decode (fetch machine) = some (.ret,1) := by
  have head := fetch_runtimeOriginalWindow_prefix
    (loaded.subwindow (skip := 4) (kept := 1) (by omega)) cs ip
    (by omega) (by rw [Binary.size]; omega)
  have bytes : (List.range 1).map (fun i => binaryByte (250+i)) = [0xc3] := by
    decide
  rw [bytes] at head
  have decoded : SectorLisp.X86.decode ([0xc3] ++ (fetch machine).drop 1) =
      some (.ret,1) := by rfl
  rw [← head,List.take_append_drop] at decoded
  exact decoded

def consTail250Instruction : RuntimeCore.Instruction :=
  .base (.base (.core .ret))

def consTail250After (machine : State) : State :=
  RuntimeCore.execute false consTail250Instruction 1 machine

theorem runtimeOriginalWindow_consTail_step_250 {image : Image}
    {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 246 6)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 250) :
    ArchitectureCore.Step machine (consTail250After machine) := by
  have core := runtimeOriginalWindow_consTail_decode_250 loaded cs ip
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base consTail250Instruction,1) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode consTail250Instruction
    rw [core]
  exact ⟨.base consTail250Instruction,1,decoded,
    .base false consTail250Instruction 1 machine⟩

/-- RET at 250 pops only SP and transfers to the saved SS word. -/
theorem consTail250After_frame (machine : State) :
    (consTail250After machine).ip =
        loadWord machine .ss (machine.regs .sp) ∧
    (consTail250After machine).regs .sp = machine.regs .sp+2 ∧
    (consTail250After machine).memory = machine.memory ∧
    (consTail250After machine).segments = machine.segments ∧
    (consTail250After machine).flags = machine.flags := by
  simp [consTail250After,consTail250Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg]

theorem consTail250After_reg_frame (machine : State) (reg : Reg)
    (different : reg ≠ .sp) :
    (consTail250After machine).regs reg = machine.regs reg := by
  simp [consTail250After,consTail250Instruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp,setReg,
    different]

/-- The local six-byte certificate is preserved by the three tail actions,
because none of LEA, XCHG or RET writes memory. -/
theorem consTail_originalWindow_after246 {image : Image} {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 246 6) :
    RuntimeOriginalWindowLoaded image (consTail246After machine) 246 6 := by
  simpa [RuntimeOriginalWindowLoaded,(consTail246After_frame machine).2.2.1]
    using loaded

theorem consTail_originalWindow_after249 {image : Image} {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 246 6) :
    RuntimeOriginalWindowLoaded image (consTail249After machine) 246 6 := by
  simpa [RuntimeOriginalWindowLoaded,(consTail249After_frame machine).2.2.2.1]
    using loaded

theorem fullCompile_consTail_steps_246_249_250 {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 246) :
    ArchitectureCore.Steps 3 machine
      (consTail250After (consTail249After (consTail246After machine))) := by
  have window := fullCompile_consTail_originalWindow compiled loaded
  have first := fullCompile_consTail_step_246 compiled loaded cs ip
  have window246 := consTail_originalWindow_after246 window
  have cs246 : (consTail246After machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [(consTail246After_frame machine).2.2.2.1] using cs
  have second := runtimeOriginalWindow_consTail_step_249 window246 cs246
    (consTail246After_ip ip)
  have window249 := consTail_originalWindow_after249 window246
  have cs249 : (consTail249After (consTail246After machine)).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [(consTail249After_frame (consTail246After machine)).2.2.2.2.1]
      using cs246
  have third := runtimeOriginalWindow_consTail_step_250 window249 cs249
    (consTail249After_ip (consTail246After_ip ip))
  exact .succ first (.succ second (.succ third (.zero _)))

/-- The locally decoded tail actions are definitionally the old Cons tail. -/
theorem consTail246_249_250_eq_cons6 (machine : State) :
    consTail250After (consTail249After (consTail246After (cons3 machine))) =
      cons6 machine := rfl

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildRuntime_consTail_getElem?
#print axioms SlispCompiler.Correctness.fullCompile_consTail_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consTail_originalWindow
#print axioms SlispCompiler.Correctness.FullImageCallPre.consTail_originalWindow
#print axioms SlispCompiler.Correctness.fetch_runtimeOriginalWindow_prefix
#print axioms SlispCompiler.Correctness.fullCompile_consTail_decode_246
#print axioms SlispCompiler.Correctness.fullCompile_consTail_step_246
#print axioms SlispCompiler.Correctness.consTail246After_frame
#print axioms SlispCompiler.Correctness.consTail246After_reg_frame
#print axioms SlispCompiler.Correctness.consTail246After_ip
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_consTail_step_249
#print axioms SlispCompiler.Correctness.consTail249After_frame
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_consTail_step_250
#print axioms SlispCompiler.Correctness.consTail250After_frame
#print axioms SlispCompiler.Correctness.fullCompile_consTail_steps_246_249_250
#print axioms SlispCompiler.Correctness.consTail246_249_250_eq_cons6
