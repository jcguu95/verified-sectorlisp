import SlispCompiler.Correctness.FullCompileLoaderCertificate

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Numeric view of one certified native-entry byte. -/
def nativeEntryByte (image : Image) (offset : Nat) : Nat :=
  (Full.nativeEntryBytes image)[offset]?.getD 0 |>.toNat

def nativeEntryAfterBx (machine : State) : State :=
  RuntimeCore.execute false
    (.moveWordImmediate .bx (BitVec.ofNat 16 2)) 3 machine

def nativeEntryAfterAx (image : Image) (machine : State) : State :=
  RuntimeCore.execute false
    (.moveWordImmediate .ax (BitVec.ofNat 16 (pointerWord image.sourceRoot))) 3
    (nativeEntryAfterBx machine)

def nativeEntryCallInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.callRelative (BitVec.ofNat 16 4))) )

def nativeEntryAfterCall (image : Image) (machine : State) : State :=
  RuntimeCore.execute false nativeEntryCallInstruction 3
    (nativeEntryAfterAx image machine)

private theorem take_range_six (count : Nat) (bound : count ≤ 6) :
    (List.range 6).take count = List.range count := by
  have alternatives : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨
      count = 4 ∨ count = 5 ∨ count = 6 := by omega
  rcases alternatives with h | h | h | h | h | h | h <;> subst count <;> rfl

/-- Relate the consumed fetch prefix to the certified bytes at the actual
    compiler-selected CS:IP.  Read-ahead bytes remain unrestricted. -/
theorem fetch_nativeEntry_prefix {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (offset count : Nat)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+offset))
    (countBound : count ≤ 6)
    (codeBound : offset+count ≤ (Full.nativeEntryBytes image).length) :
    (fetch machine).take count =
      (List.range count).map (fun i => nativeEntryByte image (offset+i)) := by
  unfold fetch
  rw [← List.map_take, take_range_six count countBound]
  apply List.map_congr_left
  intro i member
  have iBound := List.mem_range.mp member
  have byteBound : offset+i < (Full.nativeEntryBytes image).length := by omega
  have selected := List.getElem?_eq_getElem byteBound
  have address : machine.ip + BitVec.ofNat 16 i =
      BitVec.ofNat 16 (image.entry+(offset+i)) := by
    rw [ip]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (image.entry+offset) i
  rw [cs,address]
  have memoryByte := loaded (offset+i)
    (Full.nativeEntryBytes image)[offset+i] selected
  have memoryNat := congrArg BitVec.toNat memoryByte
  simpa [nativeEntryByte,selected] using memoryNat

/-- A decoder certificate over all suffixes needs only the consumed certified
    entry bytes, not all six mathematical fetch lookups. -/
theorem nativeEntry_decode_window {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (offset count : Nat)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+offset))
    (countBound : count ≤ 6)
    (codeBound : offset+count ≤ (Full.nativeEntryBytes image).length)
    {instruction : ArchitectureCore.Instruction} {length : Nat}
    (decoded : ∀ suffix : List Nat,
      ArchitectureCore.decode
        ((List.range count).map (fun i => nativeEntryByte image (offset+i)) ++ suffix) =
          some (instruction,length)) :
    ArchitectureCore.decode (fetch machine) = some (instruction,length) := by
  have consumed := fetch_nativeEntry_prefix loaded cs offset count ip
    countBound codeBound
  have window := decoded ((fetch machine).drop count)
  rw [← consumed,List.take_append_drop] at window
  exact window

theorem nativeEntry_bx_decode (image : Image) (suffix : List Nat) :
    ArchitectureCore.decode
      ((List.range 3).map (fun i => nativeEntryByte image i) ++ suffix) =
      some (.base (.moveWordImmediate .bx (BitVec.ofNat 16 2)),3) := by
  have rangeThree : List.range 3 = [0,1,2] := by decide
  rw [rangeThree]
  have logicNone : LogicCore.decode (187::2::0::suffix) = none := by rfl
  simp [nativeEntryByte,Full.nativeEntryBytes,wordBytes,
    ArchitectureCore.decode,RuntimeCore.decode,logicNone,regOfCode]

/-- The first instruction fetched from an actually loaded full image is the
    compiler's BX ← 2 setup, under the real architecture relation. -/
theorem nativeEntry_bx_step {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 image.entry) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (.moveWordImmediate .bx (BitVec.ofNat 16 2)) 3 machine) := by
  have decoded := nativeEntry_decode_window loaded cs 0 3 (by simpa using ip)
    (by decide) (by simp [Full.nativeEntryBytes,wordBytes])
    (nativeEntry_bx_decode image)
  exact ⟨.base (.moveWordImmediate .bx (BitVec.ofNat 16 2)),3,decoded,
    .base false (.moveWordImmediate .bx (BitVec.ofNat 16 2)) 3 machine⟩

theorem nativeEntry_ax_decode (image : Image) (suffix : List Nat) :
    ArchitectureCore.decode
      ((List.range 3).map (fun i => nativeEntryByte image (3+i)) ++ suffix) =
      some (.base (.moveWordImmediate .ax
        (BitVec.ofNat 16 (pointerWord image.sourceRoot))),3) := by
  have rangeThree : List.range 3 = [0,1,2] := by decide
  rw [rangeThree]
  let root := pointerWord image.sourceRoot
  have rootBytes : BitVec.ofNat 16
      (root % 256 + 256 * (root / 256 % 256)) = BitVec.ofNat 16 root := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (184::root%256::root/256%256::suffix) = none := by rfl
  simp [nativeEntryByte,Full.nativeEntryBytes,wordBytes,
    ArchitectureCore.decode,RuntimeCore.decode,logicNone,regOfCode,root,rootBytes]

theorem nativeEntry_call_decode (image : Image) (suffix : List Nat) :
    ArchitectureCore.decode
      ((List.range 3).map (fun i => nativeEntryByte image (6+i)) ++ suffix) =
      some (.base nativeEntryCallInstruction,3) := by
  have rangeThree : List.range 3 = [0,1,2] := by decide
  rw [rangeThree]
  rfl

theorem nativeEntryBytesLoaded_afterBx {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine) :
    NativeEntryBytesLoaded image (nativeEntryAfterBx machine) := by
  simpa [nativeEntryAfterBx,NativeEntryBytesLoaded,RuntimeCore.execute,
    setIp,setReg] using loaded

theorem nativeEntryBytesLoaded_afterAx {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine) :
    NativeEntryBytesLoaded image (nativeEntryAfterAx image machine) := by
  have afterBx := nativeEntryBytesLoaded_afterBx loaded
  simpa [nativeEntryAfterAx,NativeEntryBytesLoaded,RuntimeCore.execute,
    setIp,setReg] using afterBx

theorem nativeEntryAfterBx_cs {image : Image} {machine : State}
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    (nativeEntryAfterBx machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
  simpa [nativeEntryAfterBx,RuntimeCore.execute,setIp,setReg] using cs

theorem nativeEntryAfterAx_cs {image : Image} {machine : State}
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    (nativeEntryAfterAx image machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
  simpa [nativeEntryAfterAx,RuntimeCore.execute,setIp,setReg] using
    nativeEntryAfterBx_cs cs

theorem nativeEntryAfterBx_ip {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 image.entry) :
    (nativeEntryAfterBx machine).ip = BitVec.ofNat 16 (image.entry+3) := by
  simp [nativeEntryAfterBx,RuntimeCore.execute,setIp,setReg,ip,
    BitVec.ofNat_add_ofNat]

theorem nativeEntryAfterAx_ip {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 image.entry) :
    (nativeEntryAfterAx image machine).ip = BitVec.ofNat 16 (image.entry+6) := by
  simp [nativeEntryAfterAx,RuntimeCore.execute,setIp,setReg,
    nativeEntryAfterBx_ip ip,BitVec.ofNat_add_ofNat]

theorem nativeEntry_ax_step {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+3)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (.moveWordImmediate .ax
        (BitVec.ofNat 16 (pointerWord image.sourceRoot))) 3 machine) := by
  have decoded := nativeEntry_decode_window loaded cs 3 3 ip
    (by decide) (by simp [Full.nativeEntryBytes,wordBytes])
    (nativeEntry_ax_decode image)
  exact ⟨.base (.moveWordImmediate .ax
      (BitVec.ofNat 16 (pointerWord image.sourceRoot))),3,decoded,
    .base false (.moveWordImmediate .ax
      (BitVec.ofNat 16 (pointerWord image.sourceRoot))) 3 machine⟩

theorem nativeEntry_call_step {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+6)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeEntryCallInstruction 3 machine) := by
  have decoded := nativeEntry_decode_window loaded cs 6 3 ip
    (by decide) (by simp [Full.nativeEntryBytes,wordBytes])
    (nativeEntry_call_decode image)
  exact ⟨.base nativeEntryCallInstruction,3,decoded,
    .base false nativeEntryCallInstruction 3 machine⟩

/-- The full native prologue performs the two register initializations and the
    genuine near CALL into native Eval in exactly three architecture steps. -/
theorem nativeEntry_threeSteps {image : Image} {machine : State}
    (loaded : NativeEntryBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 image.entry) :
    ArchitectureCore.Steps 3 machine (nativeEntryAfterCall image machine) := by
  apply ArchitectureCore.Steps.succ (nativeEntry_bx_step loaded cs ip)
  apply ArchitectureCore.Steps.succ
    (nativeEntry_ax_step (nativeEntryBytesLoaded_afterBx loaded)
      (nativeEntryAfterBx_cs cs) (nativeEntryAfterBx_ip ip))
  apply ArchitectureCore.Steps.succ
    (nativeEntry_call_step (nativeEntryBytesLoaded_afterAx loaded)
      (nativeEntryAfterAx_cs cs) (nativeEntryAfterAx_ip ip))
  exact .zero _

theorem nativeEntryAfterCall_ip {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 image.entry) :
    (nativeEntryAfterCall image machine).ip =
      BitVec.ofNat 16 (image.entry+13) := by
  simp [nativeEntryAfterCall,nativeEntryCallInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,execute,nativeEntryAfterAx_ip ip,setIp,
    BitVec.ofNat_add_ofNat]

theorem nativeEntryAfterCall_registers {image : Image} {machine : State} :
    (nativeEntryAfterCall image machine).regs .bx = BitVec.ofNat 16 2 ∧
    (nativeEntryAfterCall image machine).regs .ax = encodePtr image.sourceRoot ∧
    (nativeEntryAfterCall image machine).regs .sp = machine.regs .sp-2 := by
  simp [nativeEntryAfterCall,nativeEntryCallInstruction,nativeEntryAfterAx,
    nativeEntryAfterBx,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    execute,setIp,setReg,setMemory,storeWord,pointerWord_encoded]

/-- The native near CALL pushes the address of the first return stub. -/
theorem nativeEntryAfterCall_returnWord {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 image.entry) :
    loadWord (nativeEntryAfterCall image machine) .ss (machine.regs .sp-2) =
      BitVec.ofNat 16 (image.entry+9) := by
  simp [nativeEntryAfterCall,nativeEntryCallInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,execute,nativeEntryAfterAx,
    nativeEntryAfterBx,loadWord,storeWord,setMemory,setIp,setReg,ip,
    write16_at,BitVec.ofNat_add_ofNat]

/-- First concrete architecture transition from the exact executable loader
    state of every successfully compiled full image. -/
theorem fullCompile_loadBiosImage_bxStep {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ArchitectureCore.Step (loadBiosImage image)
      (RuntimeCore.execute false
        (.moveWordImmediate .bx (BitVec.ofNat 16 2)) 3
        (loadBiosImage image)) := by
  have loader := loaderCorrect text image compiled
  exact nativeEntry_bx_step
    (fullCompile_loadBiosImage_nativeEntry compiled) loader.2.1 loader.1

theorem fullCompile_loadBiosImage_threeSteps {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ArchitectureCore.Steps 3 (loadBiosImage image)
      (nativeEntryAfterCall image (loadBiosImage image)) := by
  have loader := loaderCorrect text image compiled
  exact nativeEntry_threeSteps
    (fullCompile_loadBiosImage_nativeEntry compiled) loader.2.1 loader.1

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fetch_nativeEntry_prefix
#print axioms SlispCompiler.Correctness.nativeEntry_decode_window
#print axioms SlispCompiler.Correctness.nativeEntry_bx_step
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_bxStep
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_threeSteps
#print axioms SlispCompiler.Correctness.nativeEntryAfterCall_ip
#print axioms SlispCompiler.Correctness.nativeEntryAfterCall_registers
#print axioms SlispCompiler.Correctness.nativeEntryAfterCall_returnWord
