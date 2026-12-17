import SlispCompiler.Correctness.FullNativeLabel4Step

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def nativeLabel4BranchBytes : List Byte :=
  [BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03]

def NativeLabel4BranchLoaded (image : Image) (machine : State) : Prop :=
  ∀ i byte, nativeLabel4BranchBytes[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.entry+17+i))) = byte

def nativeLabel4BranchInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .below (BitVec.ofNat 16 3))))

def nativeLabel4AfterCmp (machine : State) : State :=
  RuntimeCore.execute false nativeLabel4CmpInstruction 4 machine

def nativeLabel4AfterBranch (machine : State) : State :=
  RuntimeCore.execute false nativeLabel4BranchInstruction 2
    (nativeLabel4AfterCmp machine)

def nativeLabel4TrampolineBytes : List Byte :=
  [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,BitVec.ofNat 8 0x00,
    BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff]

def NativeLabel4TrampolineLoaded (image : Image) (machine : State) : Prop :=
  ∀ i byte, nativeLabel4TrampolineBytes[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.entry+19+i))) = byte

def nativeLabel4SkipInstruction : RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 3)

def nativeLabel4ErrorInstruction : RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 65522)

def nativeLabel4GuardExit (machine : State) : State :=
  if (nativeLabel4AfterCmp machine).flags.carry then
    RuntimeCore.execute false nativeLabel4ErrorInstruction 3
      (nativeLabel4AfterBranch machine)
  else
    RuntimeCore.execute false nativeLabel4SkipInstruction 3
      (nativeLabel4AfterBranch machine)

theorem stackGuardBranchSlice_getElem? {code : List Byte}
    (guard : (code.drop 13).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03])
    {i : Nat} {byte : Byte}
    (selected : nativeLabel4BranchBytes[i]? = some byte) :
    code[17+i]? = some byte := by
  have bound : i < 2 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeLabel4BranchBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[4+i]?) guard
  have total : 4+i < 6 := by omega
  simp only [List.getElem?_take,total,↓reduceIte,List.getElem?_drop] at same
  have alternatives : i = 0 ∨ i = 1 := by omega
  rcases alternatives with rfl | rfl
  · simp [nativeLabel4BranchBytes] at selected
    subst byte
    simpa using same
  · simp [nativeLabel4BranchBytes] at selected
    subst byte
    simpa using same

theorem fullCompile_nativeLabel4BranchLoaded {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine) :
    NativeLabel4BranchLoaded image machine := by
  have guard := fullCompile_stackGuardBranchBytes compiled
  have entry := (fullCompile_nativeEntry compiled).1
  intro i byte selected
  have codeByte := stackGuardBranchSlice_getElem? guard selected
  simpa [entry,Nat.add_assoc] using loaded (17+i) byte codeByte

theorem trampolineSlice_getElem? {code : List Byte}
    (whole : (code.drop 13).take 12 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00,BitVec.ofNat 8 0xe9,
        BitVec.ofNat 8 0xf2,BitVec.ofNat 8 0xff])
    {i : Nat} {byte : Byte}
    (selected : nativeLabel4TrampolineBytes[i]? = some byte) :
    code[19+i]? = some byte := by
  have tail := congrArg (List.drop 6) whole
  have tailEq : (code.drop 19).take 6 = nativeLabel4TrampolineBytes := by
    simpa [List.drop_take,List.drop_drop,nativeLabel4TrampolineBytes,
      Nat.add_assoc] using tail
  have bound : i < 6 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeLabel4TrampolineBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) tailEq
  simp only [List.getElem?_take,bound,↓reduceIte,List.getElem?_drop,selected]
    at same
  exact same

theorem fullCompile_nativeLabel4TrampolineLoaded {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine) :
    NativeLabel4TrampolineLoaded image machine := by
  have whole := fullCompile_stackGuardTrampolineBytes compiled
  have entry := (fullCompile_nativeEntry compiled).1
  intro i byte selected
  have codeByte := trampolineSlice_getElem? whole selected
  simpa [entry,Nat.add_assoc] using loaded (19+i) byte codeByte

theorem nativeLabel4AfterCmp_memory (machine : State) :
    (nativeLabel4AfterCmp machine).memory = machine.memory := by
  simp [nativeLabel4AfterCmp,nativeLabel4CmpInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setFlags,setIp]

theorem nativeLabel4AfterCmp_segments (machine : State) :
    (nativeLabel4AfterCmp machine).segments = machine.segments := by
  simp [nativeLabel4AfterCmp,nativeLabel4CmpInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setFlags,setIp]

theorem nativeLabel4AfterBranch_memory (machine : State) :
    (nativeLabel4AfterBranch machine).memory = machine.memory := by
  cases carry : (nativeLabel4AfterCmp machine).flags.carry <;>
    simp [nativeLabel4AfterBranch,nativeLabel4BranchInstruction,
      nativeLabel4AfterCmp_memory,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,conditionHolds,carry,setIp]

theorem nativeLabel4AfterBranch_segments (machine : State) :
    (nativeLabel4AfterBranch machine).segments = machine.segments := by
  cases carry : (nativeLabel4AfterCmp machine).flags.carry <;>
    simp [nativeLabel4AfterBranch,nativeLabel4BranchInstruction,
      nativeLabel4AfterCmp_segments,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,conditionHolds,carry,setIp]

theorem NativeLabel4TrampolineLoaded.afterBranch {image : Image} {machine : State}
    (loaded : NativeLabel4TrampolineLoaded image machine) :
    NativeLabel4TrampolineLoaded image (nativeLabel4AfterBranch machine) := by
  intro i byte selected
  rw [nativeLabel4AfterBranch_memory]
  exact loaded i byte selected

theorem nativeLabel4AfterCmp_ip {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+13)) :
    (nativeLabel4AfterCmp machine).ip =
      BitVec.ofNat 16 (image.entry+17) := by
  simp [nativeLabel4AfterCmp,nativeLabel4CmpInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setFlags,setIp,ip,
    BitVec.ofNat_add_ofNat,Nat.add_assoc]

theorem NativeLabel4BranchLoaded.afterCmp {image : Image} {machine : State}
    (loaded : NativeLabel4BranchLoaded image machine) :
    NativeLabel4BranchLoaded image (nativeLabel4AfterCmp machine) := by
  intro i byte selected
  rw [nativeLabel4AfterCmp_memory]
  exact loaded i byte selected

theorem fetch_nativeLabel4_branch {image : Image} {machine : State}
    (loaded : NativeLabel4BranchLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+17)) :
    (fetch machine).take 2 = [0x72,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (image.entry+17) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (image.entry+17+i) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (image.entry+17) i
  rw [address 0,address 1]
  have b0 := loaded 0 (BitVec.ofNat 8 0x72) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x03) (by rfl)
  simp only [b0,b1,BitVec.toNat_ofNat]

theorem nativeLabel4_branch_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x72,0x03] ++ suffix) =
      some (.base nativeLabel4BranchInstruction,2) := by
  rfl

theorem nativeLabel4_branch_step {image : Image} {machine : State}
    (loaded : NativeLabel4BranchLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+17)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel4BranchInstruction 2 machine) := by
  have fetched := fetch_nativeLabel4_branch loaded cs ip
  have decoded := nativeLabel4_branch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeLabel4BranchInstruction,2,decoded,
    .base false nativeLabel4BranchInstruction 2 machine⟩

theorem fetch_nativeLabel4_skip {image : Image} {machine : State}
    (loaded : NativeLabel4TrampolineLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+19)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (image.entry+19) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (image.entry+19+i) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (image.entry+19) i
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0xe9) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x03) (by rfl)
  have b2 := loaded 2 (BitVec.ofNat 8 0x00) (by rfl)
  simp only [b0,b1,b2,BitVec.toNat_ofNat]

theorem fetch_nativeLabel4_error {image : Image} {machine : State}
    (loaded : NativeLabel4TrampolineLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+22)) :
    (fetch machine).take 3 = [0xe9,0xf2,0xff] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (image.entry+22) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (image.entry+19+(3+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg (BitVec.ofNat 16)
    omega
  rw [address 0,address 1,address 2]
  have b0 := loaded 3 (BitVec.ofNat 8 0xe9) (by rfl)
  have b1 := loaded 4 (BitVec.ofNat 8 0xf2) (by rfl)
  have b2 := loaded 5 (BitVec.ofNat 8 0xff) (by rfl)
  simp only [b0,b1,b2,BitVec.toNat_ofNat]

theorem nativeLabel4_skip_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0xe9,0x03,0x00] ++ suffix) =
      some (.base nativeLabel4SkipInstruction,3) := by rfl

theorem nativeLabel4_error_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0xe9,0xf2,0xff] ++ suffix) =
      some (.base nativeLabel4ErrorInstruction,3) := by rfl

theorem nativeLabel4_skip_step {image : Image} {machine : State}
    (loaded : NativeLabel4TrampolineLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+19)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel4SkipInstruction 3 machine) := by
  have fetched := fetch_nativeLabel4_skip loaded cs ip
  have decoded := nativeLabel4_skip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeLabel4SkipInstruction,3,decoded,
    .base false nativeLabel4SkipInstruction 3 machine⟩

theorem nativeLabel4_error_step {image : Image} {machine : State}
    (loaded : NativeLabel4TrampolineLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+22)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel4ErrorInstruction 3 machine) := by
  have fetched := fetch_nativeLabel4_error loaded cs ip
  have decoded := nativeLabel4_error_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeLabel4ErrorInstruction,3,decoded,
    .base false nativeLabel4ErrorInstruction 3 machine⟩

theorem nativeLabel4AfterBranch_ip_of_carry {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+13))
    (carry : (nativeLabel4AfterCmp machine).flags.carry = true) :
    (nativeLabel4AfterBranch machine).ip =
      BitVec.ofNat 16 (image.entry+22) := by
  have afterIp := nativeLabel4AfterCmp_ip ip
  simp [nativeLabel4AfterBranch,nativeLabel4BranchInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
    conditionHolds,carry,setIp,afterIp,BitVec.ofNat_add_ofNat,Nat.add_assoc]

theorem nativeLabel4AfterBranch_ip_of_not_carry {image : Image} {machine : State}
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+13))
    (carry : (nativeLabel4AfterCmp machine).flags.carry = false) :
    (nativeLabel4AfterBranch machine).ip =
      BitVec.ofNat 16 (image.entry+19) := by
  have afterIp := nativeLabel4AfterCmp_ip ip
  simp [nativeLabel4AfterBranch,nativeLabel4BranchInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
    conditionHolds,carry,setIp,afterIp,BitVec.ofNat_add_ofNat,Nat.add_assoc]

/-- The stack guard performs exactly two architectural steps.  Its branch
    result is exhaustive rather than assumed: carry reaches the taken short
    target at `entry+22`; no carry falls through at `entry+19`. -/
theorem fullCompile_fullImageEvalEntry_label4_cmp_branch_steps {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageEvalEntry image semantic machine limit reserve) :
    ArchitectureCore.Steps 2 machine (nativeLabel4AfterBranch machine) ∧
      (((nativeLabel4AfterCmp machine).flags.carry = true ∧
          (nativeLabel4AfterBranch machine).ip =
            BitVec.ofNat 16 (image.entry+22)) ∨
        ((nativeLabel4AfterCmp machine).flags.carry = false ∧
          (nativeLabel4AfterBranch machine).ip =
            BitVec.ofNat 16 (image.entry+19))) := by
  have cmpStep := fullCompile_fullImageEvalEntry_label4_cmp_step compiled entry
  have loaded := fullCompile_nativeLabel4BranchLoaded compiled entry.nativeCode
  have branchStep := nativeLabel4_branch_step loaded.afterCmp
    (by simpa [nativeLabel4AfterCmp_segments] using entry.codeSegment)
    (nativeLabel4AfterCmp_ip entry.entry)
  constructor
  · exact .succ cmpStep (.succ branchStep (.zero _))
  · cases carry : (nativeLabel4AfterCmp machine).flags.carry
    · have outIp := nativeLabel4AfterBranch_ip_of_not_carry entry.entry carry
      exact Or.inr ⟨rfl,outIp⟩
    · have outIp := nativeLabel4AfterBranch_ip_of_carry entry.entry carry
      exact Or.inl ⟨rfl,outIp⟩

/-- The complete assembler trampoline has two real outcomes.  Stack underflow
    (carry) executes the relocated E9 and lands at label 3 (`entry+11`);
    the normal path executes the fixed E9 +3 and continues after the guard at
    `entry+25`. -/
theorem fullCompile_fullImageEvalEntry_label4_guard_steps {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageEvalEntry image semantic machine limit reserve) :
    ArchitectureCore.Steps 3 machine (nativeLabel4GuardExit machine) ∧
      (((nativeLabel4AfterCmp machine).flags.carry = true ∧
          (nativeLabel4GuardExit machine).ip =
            BitVec.ofNat 16 (image.entry+11)) ∨
        ((nativeLabel4AfterCmp machine).flags.carry = false ∧
          (nativeLabel4GuardExit machine).ip =
            BitVec.ofNat 16 (image.entry+25))) := by
  have cmpStep := fullCompile_fullImageEvalEntry_label4_cmp_step compiled entry
  have branchLoaded := fullCompile_nativeLabel4BranchLoaded compiled entry.nativeCode
  have branchStep := nativeLabel4_branch_step branchLoaded.afterCmp
    (by simpa [nativeLabel4AfterCmp_segments] using entry.codeSegment)
    (nativeLabel4AfterCmp_ip entry.entry)
  have trampolineLoaded :=
    fullCompile_nativeLabel4TrampolineLoaded compiled entry.nativeCode
  cases carry : (nativeLabel4AfterCmp machine).flags.carry
  · have branchIp := nativeLabel4AfterBranch_ip_of_not_carry entry.entry carry
    have jumpStep := nativeLabel4_skip_step trampolineLoaded.afterBranch
      (by simpa [nativeLabel4AfterBranch_segments] using entry.codeSegment)
      branchIp
    constructor
    · simpa [nativeLabel4GuardExit,carry] using
        (ArchitectureCore.Steps.succ cmpStep
          (.succ branchStep (.succ jumpStep (.zero _))))
    · apply Or.inr
      have finalIp : (nativeLabel4GuardExit machine).ip =
          BitVec.ofNat 16 (image.entry+25) := by
        simp [nativeLabel4GuardExit,carry,nativeLabel4SkipInstruction,
          RuntimeCore.execute,branchIp,setIp,BitVec.ofNat_add_ofNat,Nat.add_assoc]
      exact ⟨rfl,finalIp⟩
  · have branchIp := nativeLabel4AfterBranch_ip_of_carry entry.entry carry
    have jumpStep := nativeLabel4_error_step trampolineLoaded.afterBranch
      (by simpa [nativeLabel4AfterBranch_segments] using entry.codeSegment)
      branchIp
    constructor
    · simpa [nativeLabel4GuardExit,carry] using
        (ArchitectureCore.Steps.succ cmpStep
          (.succ branchStep (.succ jumpStep (.zero _))))
    · apply Or.inl
      have finalIp : (nativeLabel4GuardExit machine).ip =
          BitVec.ofNat 16 (image.entry+11) := by
        simp only [nativeLabel4GuardExit,carry,↓reduceIte,
          nativeLabel4ErrorInstruction,RuntimeCore.execute,branchIp,setIp]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega
      exact ⟨rfl,finalIp⟩

/-- Loader-facing specialization of the exhaustive two-step stack guard. -/
theorem fullCompile_nativeEntryAfterCall_label4_cmp_branch_steps {text : String}
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ArchitectureCore.Steps 2 (nativeEntryAfterCall image before)
        (nativeLabel4AfterBranch (nativeEntryAfterCall image before)) ∧
      (((nativeLabel4AfterCmp (nativeEntryAfterCall image before)).flags.carry = true ∧
          (nativeLabel4AfterBranch (nativeEntryAfterCall image before)).ip =
            BitVec.ofNat 16 (image.entry+22)) ∨
        ((nativeLabel4AfterCmp (nativeEntryAfterCall image before)).flags.carry = false ∧
          (nativeLabel4AfterBranch (nativeEntryAfterCall image before)).ip =
            BitVec.ofNat 16 (image.entry+19))) :=
  fullCompile_fullImageEvalEntry_label4_cmp_branch_steps compiled
    (fullCompile_fullImageEvalEntry compiled resources initial loaded)

theorem fullCompile_nativeEntryAfterCall_label4_guard_steps {text : String}
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ArchitectureCore.Steps 3 (nativeEntryAfterCall image before)
        (nativeLabel4GuardExit (nativeEntryAfterCall image before)) ∧
      (((nativeLabel4AfterCmp (nativeEntryAfterCall image before)).flags.carry = true ∧
          (nativeLabel4GuardExit (nativeEntryAfterCall image before)).ip =
            BitVec.ofNat 16 (image.entry+11)) ∨
        ((nativeLabel4AfterCmp (nativeEntryAfterCall image before)).flags.carry = false ∧
          (nativeLabel4GuardExit (nativeEntryAfterCall image before)).ip =
            BitVec.ofNat 16 (image.entry+25))) :=
  fullCompile_fullImageEvalEntry_label4_guard_steps compiled
    (fullCompile_fullImageEvalEntry compiled resources initial loaded)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.stackGuardBranchSlice_getElem?
#print axioms SlispCompiler.Correctness.fullCompile_nativeLabel4BranchLoaded
#print axioms SlispCompiler.Correctness.nativeLabel4_branch_step
#print axioms SlispCompiler.Correctness.nativeLabel4AfterBranch_ip_of_carry
#print axioms SlispCompiler.Correctness.nativeLabel4AfterBranch_ip_of_not_carry
#print axioms SlispCompiler.Correctness.fullCompile_fullImageEvalEntry_label4_cmp_branch_steps
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_cmp_branch_steps
#print axioms SlispCompiler.Correctness.trampolineSlice_getElem?
#print axioms SlispCompiler.Correctness.fullCompile_nativeLabel4TrampolineLoaded
#print axioms SlispCompiler.Correctness.nativeLabel4_skip_step
#print axioms SlispCompiler.Correctness.nativeLabel4_error_step
#print axioms SlispCompiler.Correctness.fullCompile_fullImageEvalEntry_label4_guard_steps
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_guard_steps
