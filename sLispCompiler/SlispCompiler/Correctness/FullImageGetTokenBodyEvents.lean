import SlispCompiler.Correctness.FullImageGetTokenNative9
import SlispCompiler.Correctness.FullRuntimeOriginalWindow
import SlispCompiler.Correctness.FullImageFreshGcPrefix
import SectorLisp.X86.GetTokenKeyboardCall
import SectorLisp.X86.GetTokenKeyboardRepresentation
import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharBiosFrames
import SectorLisp.X86.PutCharReturn
import SectorLisp.X86.PutCharTraceHeads
import SectorLisp.X86.PutCharTraceCharacter

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The exact compiler block beginning at READ's keyboard label. -/
def nativeGetTokenKeyboardBlock : List Asm :=
  [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],
    .call (Full.rawLabel 149)]

private def nativeBeforeGetTokenKeyboardBlock : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174),.label 9] ++ Full.stackGuard ++
      [movReg .di .cx,.label 20,.bytes [0x88,0xd0,0x3c,0x20],
        .branch .belowOrEqual 21,
        .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,
        .bytes [0xaa,0x96]]

private theorem resultMap_getTokenKeyboardBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenKeyboardBlock ++ nativeGetTokenKeyboardBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenKeyboardBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenKeyboardBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenKeyboardBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenKeyboardBlock ++ nativeGetTokenKeyboardBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenKeyboardBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenKeyboardBlock built

theorem buildNativeAssemblyBody_getTokenKeyboardBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenKeyboardBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenKeyboardBlock
  simpa [nativeBeforeGetTokenKeyboardBlock,nativeGetTokenKeyboardBlock,
    nativeConsHeapRouteHead,nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenKeyboardBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenKeyboardBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenKeyboardBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

/-- Successful assembly resolves label21 and installs the exact XOR AX,AX;
    INT 16h; MOV BP,AX bytes.  The following source item is the real CALL149. -/
theorem assemble_nativeGetToken_label21_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 21 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 6 =
        [0x31,0xc0,0xcd,0x16,0x89,0xc5].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_getTokenKeyboardBlock built
  have literalShape : items = before ++ .label 21 ::
      .bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5] ::
      .call (Full.rawLabel 149) :: after := by
    simpa [nativeGetTokenKeyboardBlock,List.append_assoc] using shape
  exact assemble_label_literal_bytes literalShape assembled

/-- The same successful assembly also publishes the genuine relocated E8
    whose destination is the original raw149 body. -/
theorem assemble_nativeGetToken_label21_call_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target rawTarget,
      lookupLabel labels 21 = .ok target ∧
      lookupLabel labels (Full.rawLabel 149) = .ok rawTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 9 =
        ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
          relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ :=
    buildNativeAssembly_getTokenKeyboardBlock built
  have literalShape : items = before ++ .label 21 ::
      .bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5] ::
      .call (Full.rawLabel 149) :: after := by
    simpa [nativeGetTokenKeyboardBlock,List.append_assoc] using shape
  simpa [List.append_assoc] using
    (assemble_label_literal_call_prefix literalShape assembled)

def NativeGetTokenKeyboardCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 21 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 6 =
      [0x31,0xc0,0xcd,0x16,0x89,0xc5].map (BitVec.ofNat 8)

def NativeGetTokenKeyboardCallCodeProvenance (image : Image) : Prop :=
  ∃ target rawTarget,
    lookupLabel image.labels 21 = .ok target ∧
    lookupLabel image.labels (Full.rawLabel 149) = .ok rawTarget ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9 =
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGetTokenKeyboardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeGetTokenKeyboardCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenKeyboardCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGetToken_label21_bytes]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeGetTokenKeyboardCallCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeGetTokenKeyboardCallCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenKeyboardCallCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeGetToken_label21_call_bytes]

theorem fullCompile_nativeGetTokenKeyboardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeGetTokenKeyboardCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGetTokenKeyboardCode_satisfies source) compiled

theorem fullCompile_nativeGetTokenKeyboardCallCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeGetTokenKeyboardCallCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeGetTokenKeyboardCallCode_satisfies source) compiled

/-- Raw149 is an external original-runtime label, so successful full-image
    assembly resolves it to the exact runtime offset 149. -/
theorem assemble_rawLabel149 {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset))) = .ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 149) = .ok 149 := by
  apply assemble_external_lookup (assembled := assembled)
  rfl

set_option maxHeartbeats 1000000 in
theorem compileImage_rawLabel149_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      lookupLabel image.labels (Full.rawLabel 149) = .ok 149) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_rawLabel149]

theorem fullCompile_rawLabel149 {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    lookupLabel image.labels (Full.rawLabel 149) = .ok 149 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (post := fun image =>
        lookupLabel image.labels (Full.rawLabel 149) = .ok 149)
      (compileImage_rawLabel149_satisfies source) compiled

def NativeGetTokenKeyboardLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    ([0x31,0xc0,0xcd,0x16,0x89,0xc5].map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

/-- Full-image keyboard firmware must frame the executable segment in addition
    to the legacy boot-runtime interval.  This is an explicit environment ABI,
    not a claim that arbitrary firmware has no writes. -/
structure FullImageKeyboardFirmwareFrame (compiledImage : Image)
    (before exited : State) (flagsImage : Word) : Prop
    extends KeyboardFirmwareFrame before exited flagsImage where
  nativeBytes : ∀ offset, offset < 65536 →
    exited.memory (physical (BitVec.ofNat 16 compiledImage.executionSegment)
      (BitVec.ofNat 16 offset)) =
    (interruptData before (BitVec.ofNat 8 22) 2 flagsImage).memory
      (physical (BitVec.ofNat 16 compiledImage.executionSegment)
        (BitVec.ofNat 16 offset))

theorem CodeBytesLoaded.fullImage_keyboard_iret {text : String}
    {image : Image} {before exited : State} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image before)
    (layout : InterruptLayout before)
    (frame : FullImageKeyboardFirmwareFrame image before exited flagsImage) :
    CodeBytesLoaded image (iretData exited) := by
  intro i byte selected
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have offsetBound : image.layout.codeStart+i < 65536 :=
    codeOffset_lt addresses.codeBound selected
  let point := physical (BitVec.ofNat 16 image.executionSegment)
    (BitVec.ofNat 16 (image.layout.codeStart+i))
  have pointNat : point.toNat = 131072+(image.layout.codeStart+i) := by
    simp only [point]
    rw [addresses.executionSegment,
      physical_ofNat_no_wrap (segment := 0x2000)
        (offset := image.layout.codeStart+i) (by decide) offsetBound (by omega)]
    simp [Nat.mod_eq_of_lt (by omega :
      131072+(image.layout.codeStart+i) < 1048576)]
  have above : 31744+(before.regs .sp).toNat ≤ point.toNat := by
    rw [pointNat]
    have := layout.upper
    omega
  have entered := interrupt_byte_frame layout (BitVec.ofNat 8 22) 2
    flagsImage (p := point) (Or.inr above)
  exact (frame.nativeBytes (image.layout.codeStart+i) offsetBound).trans
    (entered.trans (loaded i byte selected))

/-- The same full-image firmware frame preserves every compiler-patched
    runtime byte, not only the native-code array. -/
theorem RuntimePatchesLoaded.fullImage_keyboard_iret {text : String}
    {image : Image} {before exited : State} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image before)
    (layout : InterruptLayout before)
    (frame : FullImageKeyboardFirmwareFrame image before exited flagsImage) :
    RuntimePatchesLoaded image (iretData exited) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro offset byte member
  have offsetBound := addresses.runtimeOffsets offset byte member
  let point := physical (BitVec.ofNat 16 image.executionSegment)
    (BitVec.ofNat 16 offset)
  have pointNat : point.toNat = 131072+offset := by
    dsimp [point]
    rw [addresses.executionSegment,fullCode_physical offsetBound]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (fullCode_range offsetBound)]
  have pointRange : point.toNat < 1048576 := by
    rw [pointNat]
    calc
      131072+offset < 131072+65536 := Nat.add_lt_add_left offsetBound 131072
      _ < 1048576 := by decide
  have above : 31744+(before.regs .sp).toNat ≤ point.toNat := by
    rw [pointNat]
    have := layout.upper
    omega
  have entered := interrupt_byte_frame layout (BitVec.ofNat 8 22) 2
    flagsImage (p := point) (Or.inr above)
  exact (frame.nativeBytes offset offsetBound).trans
    (entered.trans (loaded offset byte member))

/-- A teletype firmware call in the full image must protect the actual
    compiler execution segment in addition to the legacy boot-runtime
    interval.  This is an explicit environment ABI, not a global RAM frame. -/
structure FullImageTeletypeFirmwareFrame (compiledImage : Image)
    (before exited : State) (flagsImage : Word) : Prop
    extends PutCharFirmwareFrame before exited flagsImage where
  nativeBytes : ∀ offset, offset < 65536 →
    exited.memory (physical (BitVec.ofNat 16 compiledImage.executionSegment)
      (BitVec.ofNat 16 offset)) =
    (interruptData before (BitVec.ofNat 8 16) 2 flagsImage).memory
      (physical (BitVec.ofNat 16 compiledImage.executionSegment)
        (BitVec.ofNat 16 offset))

/-- The explicit full-image teletype frame preserves every compiler-patched
    runtime byte across the real INT10 firmware body and IRET. -/
theorem RuntimePatchesLoaded.fullImage_teletype_iret {text : String}
    {image : Image} {before exited : State} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image before)
    (layout : InterruptLayout before)
    (frame : FullImageTeletypeFirmwareFrame image before exited flagsImage) :
    RuntimePatchesLoaded image (iretData exited) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro offset byte member
  have offsetBound := addresses.runtimeOffsets offset byte member
  let point := physical (BitVec.ofNat 16 image.executionSegment)
    (BitVec.ofNat 16 offset)
  have pointNat : point.toNat = 131072+offset := by
    dsimp [point]
    rw [addresses.executionSegment,fullCode_physical offsetBound]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (fullCode_range offsetBound)]
  have above : 31744+(before.regs .sp).toNat ≤ point.toNat := by
    rw [pointNat]
    have := layout.upper
    omega
  have entered := interrupt_byte_frame layout (BitVec.ofNat 8 16) 2
    flagsImage (p := point) (Or.inr above)
  exact (frame.nativeBytes offset offsetBound).trans
    (entered.trans (loaded offset byte member))

/-- Decoder composition through MOV BP,AX and the compiler-relocated CALL
    raw149 after the verified full-image firmware frame. -/
def NativeGetTokenKeyboardCallLoaded (image : Image) (machine : State)
    (target rawTarget : Nat) : Prop :=
  ∀ i byte,
    (([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
      relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

private theorem nativeGetTokenKeyboardCallLoaded_of_code {image : Image}
    {machine : State} {target rawTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 9 =
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeGetTokenKeyboardCallLoaded image machine target rawTarget := by
  intro i byte selected
  have expectedLength :
      (([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8)).length = 9 := by
    simp [relativeBytes,wordBytes]
  have bound : i < 9 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    rw [expectedLength] at inside
    exact inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) window
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded (target-image.layout.codeStart+i) byte same
  have address : image.layout.codeStart+
      (target-image.layout.codeStart+i) = target+i := by omega
  simpa [address] using memoryByte

def nativeGetTokenCacheInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.mov (.reg .bp) (.reg .ax))) )

def fullImageGetTokenKeyboardCached (machine : State) : State :=
  RuntimeCore.execute false nativeGetTokenCacheInstruction 2 machine

private theorem nativeGetToken_cache_step {image : Image} {machine : State}
    {target rawTarget : Nat}
    (loaded : NativeGetTokenKeyboardCallLoaded image machine target rawTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    ArchitectureCore.Step machine (fullImageGetTokenKeyboardCached machine) ∧
      RuntimeCore.Step machine (fullImageGetTokenKeyboardCached machine) := by
  have b0 := loaded 4 (BitVec.ofNat 8 0x89) (by
    simp [relativeBytes,wordBytes])
  have b1 := loaded 5 (BitVec.ofNat 8 0xc5) (by
    simp [relativeBytes,wordBytes])
  have fetched : (fetch machine).take 2 = [0x89,0xc5] := by
    unfold fetch
    rw [← List.map_take]
    have range : (List.range 6).take 2 = [0,1] := by decide
    rw [range]
    simp only [List.map_cons,List.map_nil]
    rw [cs,ip]
    have address (i : Nat) :
        BitVec.ofNat 16 (target+4) + BitVec.ofNat 16 i =
          BitVec.ofNat 16 (target+(4+i)) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+4) i
    rw [address 0,address 1]
    simp only [b0,b1,BitVec.toNat_ofNat]
  have decoded : ArchitectureCore.decode
      ([0x89,0xc5] ++ (fetch machine).drop 2) =
        some (.base nativeGetTokenCacheInstruction,2) := by rfl
  rw [← fetched,List.take_append_drop] at decoded
  have actual : ArchitectureCore.Step machine
      (fullImageGetTokenKeyboardCached machine) :=
    ⟨.base nativeGetTokenCacheInstruction,2,decoded,
      .base false nativeGetTokenCacheInstruction 2 machine⟩
  have recognized : RuntimeCore.decode (fetch machine) =
      some (nativeGetTokenCacheInstruction,2) := by
    have certificate : RuntimeCore.decode
        ([0x89,0xc5] ++ (fetch machine).drop 2) =
          some (nativeGetTokenCacheInstruction,2) := by rfl
    rwa [← fetched,List.take_append_drop] at certificate
  exact ⟨actual,ArchitectureCore.base_step_restrict recognized actual⟩

def nativeGetTokenRawCallDisplacement (target rawTarget : Nat) : Word :=
  BitVec.ofNat 16 ((rawTarget+65536-(target+9)) % 65536)

def nativeGetTokenRawCallInstruction (target rawTarget : Nat) :
    RuntimeCore.Instruction :=
  .base (.base (.core (.callRelative
    (nativeGetTokenRawCallDisplacement target rawTarget))))

def fullImageGetTokenRawCalled (machine : State) (target rawTarget : Nat) : State :=
  RuntimeCore.execute false
    (nativeGetTokenRawCallInstruction target rawTarget) 3 machine

/-- The relocated native CALL really enters the original raw149 address.
    This is a modular 16-bit identity, not an assumed callee endpoint. -/
theorem fullImageGetTokenRawCalled_ip {machine : State} {target rawTarget : Nat}
    (targetBound : target+9 ≤ 65536) (rawTargetBound : rawTarget < 65536)
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    (fullImageGetTokenRawCalled machine target rawTarget).ip =
      BitVec.ofNat 16 rawTarget := by
  simp [fullImageGetTokenRawCalled,nativeGetTokenRawCallInstruction,
    nativeGetTokenRawCallDisplacement,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute,SectorLisp.X86.execute,setIp,setReg,storeWord,setMemory,ip]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

/-- The same CALL allocates exactly one near-return word. -/
theorem fullImageGetTokenRawCalled_sp {machine : State} {target rawTarget : Nat} :
    (fullImageGetTokenRawCalled machine target rawTarget).regs .sp =
      machine.regs .sp-2 := by
  simp [fullImageGetTokenRawCalled,nativeGetTokenRawCallInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,setIp,setReg,storeWord,setMemory]

/-- The return word stored by the relocated CALL is the instruction following
    its E8 immediate, namely label21 plus nine bytes. -/
theorem fullImageGetTokenRawCalled_returnWord {machine : State}
    {target rawTarget : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    loadWord (fullImageGetTokenRawCalled machine target rawTarget) .ss
        ((fullImageGetTokenRawCalled machine target rawTarget).regs .sp) =
      BitVec.ofNat 16 (target+9) := by
  simp [fullImageGetTokenRawCalled,nativeGetTokenRawCallInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,setIp,setReg,storeWord,setMemory,loadWord,ip,
    write16_at,BitVec.ofNat_add_ofNat,Nat.add_assoc]

private theorem nativeGetToken_raw_call_step {image : Image} {machine : State}
    {target rawTarget : Nat}
    (loaded : NativeGetTokenKeyboardCallLoaded image machine target rawTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    ArchitectureCore.Step machine
        (fullImageGetTokenRawCalled machine target rawTarget) ∧
      RuntimeCore.Step machine
        (fullImageGetTokenRawCalled machine target rawTarget) := by
  let displacement := (rawTarget+65536-(target+9)) % 65536
  have b0 := loaded 6 (BitVec.ofNat 8 0xe8) (by
    simp [relativeBytes,wordBytes])
  have b1 := loaded 7 (BitVec.ofNat 8 (displacement % 256)) (by
    simp [relativeBytes,wordBytes,displacement])
  have b2 := loaded 8 (BitVec.ofNat 8 (displacement / 256 % 256)) (by
    simp [relativeBytes,wordBytes,displacement])
  have fetched : (fetch machine).take 3 =
      [0xe8,displacement % 256,displacement / 256 % 256] := by
    unfold fetch
    rw [← List.map_take]
    have range : (List.range 6).take 3 = [0,1,2] := by decide
    rw [range]
    simp only [List.map_cons,List.map_nil]
    rw [cs,ip]
    have address (i : Nat) :
        BitVec.ofNat 16 (target+6) + BitVec.ofNat 16 i =
          BitVec.ofNat 16 (target+(6+i)) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+6) i
    rw [address 0,address 1,address 2]
    simp only [b0,b1,b2,BitVec.toNat_ofNat]
    have lowBound : displacement % 256 < 256 := Nat.mod_lt _ (by decide)
    have highBound : displacement / 256 % 256 < 256 :=
      Nat.mod_lt _ (by decide)
    simp only [Nat.mod_eq_of_lt (by decide : 232 < 256),
      Nat.mod_eq_of_lt lowBound,Nat.mod_eq_of_lt highBound]
  have displacementBound : displacement < 65536 := by
    exact Nat.mod_lt _ (by decide)
  have displacementBytes : displacement % 256 +
      256 * (displacement / 256 % 256) = displacement := by omega
  have core : SectorLisp.X86.decode (fetch machine) =
      some (.callRelative (BitVec.ofNat 16 displacement),3) := by
    have decoded : SectorLisp.X86.decode
        ([0xe8,displacement % 256,displacement / 256 % 256] ++
          (fetch machine).drop 3) =
        some (.callRelative (BitVec.ofNat 16 displacement),3) := by
      change some (SectorLisp.X86.Instruction.callRelative (BitVec.ofNat 16
        (displacement % 256 + 256 * (displacement / 256 % 256))),3) = _
      rw [displacementBytes]
    rw [← fetched,List.take_append_drop] at decoded
    exact decoded
  have decoded : ArchitectureCore.decode (fetch machine) =
      some (.base (nativeGetTokenRawCallInstruction target rawTarget),3) := by
    unfold ArchitectureCore.decode RuntimeCore.decode LogicCore.decode
      FullCore.decode nativeGetTokenRawCallInstruction
      nativeGetTokenRawCallDisplacement
    rw [core]
  have actual : ArchitectureCore.Step machine
      (fullImageGetTokenRawCalled machine target rawTarget) :=
    ⟨.base (nativeGetTokenRawCallInstruction target rawTarget),3,decoded,
      .base false _ 3 machine⟩
  have recognized : RuntimeCore.decode (fetch machine) =
      some (nativeGetTokenRawCallInstruction target rawTarget,3) := by
    unfold RuntimeCore.decode LogicCore.decode FullCore.decode
      nativeGetTokenRawCallInstruction nativeGetTokenRawCallDisplacement
    rw [core]
  exact ⟨actual,ArchitectureCore.base_step_restrict recognized actual⟩

/-- A full-image firmware frame makes the post-BIOS native continuation
    executable: the actual MOV BP,AX and the compiler-relocated CALL raw149
    form two architecture steps. -/
theorem fullCompile_getToken_postBios_cache_rawCall {text : String}
    {image : Image} {before exited : State} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image before)
    (layout : InterruptLayout before)
    (frame : FullImageKeyboardFirmwareFrame image before exited flagsImage)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    ∃ target rawTarget,
      lookupLabel image.labels 21 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 149) = .ok rawTarget ∧
      (before.ip = BitVec.ofNat 16 (target+2) →
        ArchitectureCore.Steps 2 (iretData exited)
          (fullImageGetTokenRawCalled
            (fullImageGetTokenKeyboardCached (iretData exited))
            target rawTarget)) := by
  obtain ⟨target,rawTarget,found,rawFound,bound,window⟩ :=
    fullCompile_nativeGetTokenKeyboardCallCode compiled
  refine ⟨target,rawTarget,found,rawFound,?_⟩
  intro entry
  have returned := bios_iret_return layout (BitVec.ofNat 8 22) 2
    flagsImage frame.toKeyboardFirmwareFrame.returned
  have outIp : (iretData exited).ip = BitVec.ofNat 16 (target+4) := by
    rw [returned.1,entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  have outCs : (iretData exited).segments .cs =
      BitVec.ofNat 16 image.executionSegment := returned.2.1.trans cs
  have outCode := code.fullImage_keyboard_iret compiled layout frame
  have outLoaded := nativeGetTokenKeyboardCallLoaded_of_code bound window outCode
  have cacheStep := nativeGetToken_cache_step outLoaded outCs outIp
  have cacheLoaded : NativeGetTokenKeyboardCallLoaded image
      (fullImageGetTokenKeyboardCached (iretData exited)) target rawTarget := by
    intro i byte selected
    simpa [fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg] using
        outLoaded i byte selected
  have cacheCs : (fullImageGetTokenKeyboardCached (iretData exited)).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg] using outCs
  have cacheIp : (fullImageGetTokenKeyboardCached (iretData exited)).ip =
      BitVec.ofNat 16 (target+6) := by
    simp [fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg,outIp,
      BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have callStep := nativeGetToken_raw_call_step cacheLoaded cacheCs cacheIp
  exact .succ cacheStep.1 (.succ callStep.1 (.zero _))

private theorem nativeGetTokenKeyboardCall_target_bound {image : Image}
    {target rawTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 9 =
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes rawTarget (target+9)).map (BitVec.ofNat 8))
    (codeBound : image.layout.codeStart+image.code.length ≤ 65536) :
    target+9 ≤ 65536 := by
  have lengthEq := congrArg List.length window
  simp [relativeBytes,wordBytes] at lengthEq
  omega

/-- The post-BIOS two-Step continuation exposes the real near-CALL ABI:
    raw149 is the callee IP, SP decreases by two, and label21+9 is stored as
    the return word. -/
theorem fullCompile_getToken_postBios_raw149_post {text : String}
    {image : Image} {before exited : State} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image before)
    (layout : InterruptLayout before)
    (frame : FullImageKeyboardFirmwareFrame image before exited flagsImage)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    ∃ target,
      lookupLabel image.labels 21 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 149) = .ok 149 ∧
      (before.ip = BitVec.ofNat 16 (target+2) →
        let preCall := fullImageGetTokenKeyboardCached (iretData exited)
        let called := fullImageGetTokenRawCalled preCall target 149
        ArchitectureCore.Steps 2 (iretData exited) called ∧
        called.ip = BitVec.ofNat 16 149 ∧
        called.regs .sp = preCall.regs .sp-2 ∧
        loadWord called .ss (called.regs .sp) = BitVec.ofNat 16 (target+9)) := by
  obtain ⟨target,rawTarget,found,rawFound,baseBound,window⟩ :=
    fullCompile_nativeGetTokenKeyboardCallCode compiled
  have rawExact := fullCompile_rawLabel149 compiled
  have rawEq : rawTarget = 149 := by
    rw [rawFound] at rawExact
    injection rawExact
  subst rawTarget
  refine ⟨target,found,rawExact,?_⟩
  intro entry
  have run := fullCompile_getToken_postBios_cache_rawCall compiled code layout
    frame cs
  obtain ⟨runTarget,runRaw,runFound,runRawFound,steps⟩ := run
  have targetEq : runTarget = target := by
    rw [found] at runFound
    injection runFound with same
    exact same.symm
  have rawEq : runRaw = 149 := by
    rw [rawExact] at runRawFound
    injection runRawFound with same
    exact same.symm
  subst runTarget
  subst runRaw
  have returned := bios_iret_return layout (BitVec.ofNat 8 22) 2
    flagsImage frame.toKeyboardFirmwareFrame.returned
  have outIp : (iretData exited).ip = BitVec.ofNat 16 (target+4) := by
    rw [returned.1,entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  have cacheIp : (fullImageGetTokenKeyboardCached (iretData exited)).ip =
      BitVec.ofNat 16 (target+6) := by
    simp [fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg,outIp,
      BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have targetBound := nativeGetTokenKeyboardCall_target_bound baseBound window
    (fullCompile_loaderCertificate compiled).addresses.codeBound
  dsimp only
  exact ⟨steps entry,
    fullImageGetTokenRawCalled_ip targetBound (by decide) cacheIp,
    fullImageGetTokenRawCalled_sp,
    fullImageGetTokenRawCalled_returnWord cacheIp⟩

/-- The same full keyboard→MOV→CALL chain automatically transports the
    compiler-patched runtime.  Its only extra resource premise says that the
    actual near-CALL return word lies in the boot-data stack region. -/
theorem fullCompile_getToken_postBios_raw149_runtime {text : String}
    {image : Image} {before exited : State} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before)
    (layout : InterruptLayout before)
    (frame : FullImageKeyboardFirmwareFrame image before exited flagsImage)
    (ss : before.segments .ss = 0x7c0)
    (callUpper :
      ((fullImageGetTokenKeyboardCached (iretData exited)).regs .sp-2).toNat+1 <
        32768) :
    ∃ target,
      lookupLabel image.labels 21 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 149) = .ok 149 ∧
      RuntimePatchesLoaded image
        (fullImageGetTokenRawCalled
          (fullImageGetTokenKeyboardCached (iretData exited)) target 149) := by
  obtain ⟨target,rawTarget,found,rawFound,_,_⟩ :=
    fullCompile_nativeGetTokenKeyboardCallCode compiled
  have rawExact := fullCompile_rawLabel149 compiled
  have rawEq : rawTarget = 149 := by
    rw [rawFound] at rawExact
    injection rawExact
  subst rawTarget
  refine ⟨target,found,rawExact,?_⟩
  have runtimeOut := runtime.fullImage_keyboard_iret compiled layout frame
  let preCall := fullImageGetTokenKeyboardCached (iretData exited)
  have runtimePreCall : RuntimePatchesLoaded image preCall := by
    simpa [preCall,RuntimePatchesLoaded,fullImageGetTokenKeyboardCached,
      nativeGetTokenCacheInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,readOperand,setIp,
      setReg] using runtimeOut
  have exitedSs : exited.segments .ss = before.segments .ss :=
    frame.toKeyboardFirmwareFrame.segments .ss (by decide)
  have preCallSs : preCall.segments .ss = 0x7c0 := by
    simpa [preCall,fullImageGetTokenKeyboardCached,
      nativeGetTokenCacheInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,writeOperand,readOperand,setIp,
      setReg,iretData] using exitedSs.trans ss
  let callNext := setIp preCall (preCall.ip+3)
  let callBefore := setReg callNext .sp (preCall.regs .sp-2)
  have runtimeBefore : RuntimePatchesLoaded image callBefore := by
    simpa [RuntimePatchesLoaded,callBefore,callNext,setReg,setIp] using
      runtimePreCall
  have runtimeStore := runtimeBefore.fullImage_stack_store compiled
    (st := callBefore) (offset := preCall.regs .sp-2)
    (value := callNext.ip)
    (by simpa [callBefore,callNext,setReg,setIp] using preCallSs) callUpper
  simpa [RuntimePatchesLoaded,fullImageGetTokenRawCalled,
    nativeGetTokenRawCallInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute,SectorLisp.X86.execute,callBefore,callNext,setReg,setIp]
    using runtimeStore

private theorem nativeGetTokenKeyboardLoaded_of_code {image : Image}
    {machine : State} {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 6 =
      [0x31,0xc0,0xcd,0x16,0x89,0xc5].map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeGetTokenKeyboardLoaded image machine target := by
  intro i byte selected
  have bound : i < 6 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) window
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded (target-image.layout.codeStart+i) byte same
  have address : image.layout.codeStart+
      (target-image.layout.codeStart+i) = target+i := by omega
  simpa [address] using memoryByte

def nativeGetTokenClearInstruction : RuntimeCore.Instruction :=
  .base (.xorWord .ax .ax)

def fullImageGetTokenKeyboardCleared (machine : State) : State :=
  RuntimeCore.execute false nativeGetTokenClearInstruction 2 machine

private theorem fetch_nativeGetToken_clear {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeGetTokenKeyboardLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    (fetch machine).take 2 = [0x31,0xc0] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 target + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+i) := BitVec.ofNat_add_ofNat target i
  rw [address 0,address 1]
  have b0 := loaded 0 (BitVec.ofNat 8 0x31) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0xc0) (by rfl)
  simp only [b0,b1,BitVec.toNat_ofNat]

private theorem nativeGetToken_clear_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeGetTokenKeyboardLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Step machine (fullImageGetTokenKeyboardCleared machine) := by
  have fetched := fetch_nativeGetToken_clear loaded cs ip
  have decoded : ArchitectureCore.decode
      ([0x31,0xc0] ++ (fetch machine).drop 2) =
        some (.base nativeGetTokenClearInstruction,2) := by rfl
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeGetTokenClearInstruction,2,decoded,
    .base false nativeGetTokenClearInstruction 2 machine⟩

/-- The compiler-resolved label21 executes its actual XOR AX,AX and then one
    supplied finite INT16/firmware/IRET machine call.  The resulting singleton
    event is ordered by `BiosExecution` and consumes exactly the key certified
    by that call.  No native-code preservation after firmware is assumed. -/
theorem fullCompile_getToken_label21_keyboard_event {text : String}
    {image : Image} {machine out : State} {world after : BiosWorld}
    {key : BiosKey} {firmwareCount : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (call : BiosMachineCall firmwareCount
      (fullImageGetTokenKeyboardCleared machine) out world after
      (.keyboard key)) :
    ∃ target, lookupLabel image.labels 21 = .ok target ∧
      (machine.ip = BitVec.ofNat 16 target →
      ArchitectureCore.Steps (firmwareCount+1) machine out ∧
      SectorLisp.X86.BiosExecution (firmwareCount+1) machine out world after
        [.keyboard key] ∧
      observeBiosEvents world [.keyboard key] = some after) := by
  obtain ⟨target,found,bound,window⟩ :=
    fullCompile_nativeGetTokenKeyboardCode compiled
  refine ⟨target,found,?_⟩
  intro ip
  have loaded := nativeGetTokenKeyboardLoaded_of_code bound window code
  have first := nativeGetToken_clear_step loaded cs ip
  have run : SectorLisp.X86.BiosExecution (firmwareCount+1) machine out world after
      [.keyboard key] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (SectorLisp.X86.BiosExecution.cpu (ArchitectureCore.base_step_restrict
        (by
          have fetched := fetch_nativeGetToken_clear loaded cs ip
          have decoded : RuntimeCore.decode
              ([0x31,0xc0] ++ (fetch machine).drop 2) =
                some (nativeGetTokenClearInstruction,2) := by rfl
          rwa [← fetched,List.take_append_drop] at decoded)
        first)
        (SectorLisp.X86.BiosExecution.service call
          (SectorLisp.X86.BiosExecution.zero out after)))
  exact ⟨bios_execution_steps run,run,bios_execution_observed run⟩

/-- The original raw149 MOV/INT window is disjoint from every compiler
    runtime patch.  This is a local fact, not a claim that the entire legacy
    runtime remains unchanged. -/
theorem buildRuntime_raw149_window_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 147 ≤ index) (upper : index < 159) :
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

/-- Successful full compilation exposes the exact original raw149 MOV and
    INT10 bytes from the actually patched runtime image. -/
theorem fullCompile_raw149_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 149 4 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_raw149_window_value built
    (index := 149+i) (by omega) (by omega)
  have listSelected : runtime.toList[149+i]? =
      some (binaryByte (149+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (149+i),149+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (149+i) (BitVec.ofNat 8 (binaryByte (149+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

/-- The unpatched original window also includes CMP153, JE155, XCHG157 and
    RET158.  It is deliberately local: other runtime offsets may be patched. -/
theorem fullCompile_raw149_returnWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 149 10 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_raw149_window_value built
    (index := 149+i) (by omega) (by omega)
  have listSelected : runtime.toList[149+i]? =
      some (binaryByte (149+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (149+i),149+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (149+i) (BitVec.ofNat 8 (binaryByte (149+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

/-- The carriage-return route additionally needs the actual XOR AL,7 at
    raw147; this local window remains disjoint from every runtime patch. -/
theorem fullCompile_raw147_returnWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 147 12 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_raw149_window_value built
    (index := 147+i) (by omega) (by omega)
  have listSelected : runtime.toList[147+i]? =
      some (binaryByte (147+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (147+i),147+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (147+i) (BitVec.ofNat 8 (binaryByte (147+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

/-- The full-image execution segment decodes the actual raw149 MOV AH,0Eh,
    rather than reusing the legacy boot-segment `RuntimeCodeLoaded` contract. -/
theorem runtimeOriginalWindow_raw149_step {image : Image} {machine : State}
    (loaded : RuntimeOriginalWindowLoaded image machine 149 4)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 149) :
    RuntimeCore.Step machine (putCharRequestState machine) := by
  have moveWindow := loaded.subwindow (skip := 0) (kept := 2) (by decide)
  have consumed := fetch_runtimeOriginalWindow_prefix moveWindow cs entry
    (by decide) (by rw [Binary.size]; decide)
  have decoded : RuntimeCore.decode
      ((List.range 2).map (fun i => binaryByte (149+i)) ++
        (fetch machine).drop 2) =
      some (.moveByte (.reg .ah) (.immediate (BitVec.ofNat 8 14)),2) := by
    rfl
  rw [← consumed,List.take_append_drop] at decoded
  refine ⟨false,?_⟩
  unfold RuntimeCore.stepWithAuxiliary
  rw [decoded]
  rfl

/-- One actual raw149 CPU instruction followed by an explicitly supplied
    finite INT10/firmware/IRET witness emits exactly one ordered teletype
    event.  The near-CALL return word at the callee stack top survives the
    firmware call; no successful READ/token result is assumed. -/
theorem fullCompile_raw149_teletype_prefix {text : String} {image : Image}
    {called : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image called)
    (cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : called.ip = BitVec.ofNat 16 149)
    (layout : InterruptLayout called)
    (stackBound : (called.regs .sp).toNat+1 < 32768)
    (witness : TeletypeFirmwareWitness (putCharRequestState called) world) :
    let requestState := putCharRequestState called
    let out := iretData witness.exited
    ArchitectureCore.Steps (1+(witness.firmwareCount+2)) called out ∧
    SectorLisp.X86.BiosExecution (1+(witness.firmwareCount+2)) called out world witness.after
      [.teletype witness.request] ∧
    observeBiosEvents world [.teletype witness.request] = some witness.after ∧
    PutCharBiosPost requestState out witness.request world witness.after ∧
    loadWord out .ss (out.regs .sp) =
      loadWord called .ss (called.regs .sp) := by
  let requestState := putCharRequestState called
  have window := fullCompile_raw149_originalWindow compiled runtime
  have first : RuntimeCore.Step called requestState :=
    runtimeOriginalWindow_raw149_step window cs entry
  have requestFrame := put_char_request_frame called
  have requestIp : requestState.ip = 151 := by
    change called.ip+2=151
    rw [entry]
    rfl
  have requestWindow : RuntimeOriginalWindowLoaded image requestState 149 4 := by
    simpa [RuntimeOriginalWindowLoaded,requestState,requestFrame.2.2.1,
      requestFrame.2.2.2.1] using window
  have intWindow := requestWindow.subwindow (skip := 2) (kept := 2) (by decide)
  have consumed := fetch_runtimeOriginalWindow_prefix intWindow
    (by simpa [requestState,requestFrame.2.2.2.1] using cs) requestIp
    (by decide) (by rw [Binary.size]; decide)
  have decoded : ArchitectureCore.decode (fetch requestState) =
      some (.interrupt (BitVec.ofNat 8 16),2) := by
    have certificate : ArchitectureCore.decode
        ((List.range 2).map (fun i => binaryByte (151+i)) ++
          (fetch requestState).drop 2) =
        some (.interrupt (BitVec.ofNat 8 16),2) := by rfl
    rwa [← consumed,List.take_append_drop] at certificate
  have requestSp : requestState.regs .sp = called.regs .sp :=
    requestFrame.2.2.2.2.2 .sp (by decide)
  have requestSegments : requestState.segments = called.segments :=
    requestFrame.2.2.2.1
  have requestLayout : InterruptLayout requestState :=
    ⟨(congrFun requestSegments .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,
      by rw [requestSp]; exact layout.upper⟩
  have serviced := put_char_bios_call_execution requestLayout requestIp
    witness.valid decoded witness.firmware witness.returned witness.service
    witness.abi
  have cpu : SectorLisp.X86.BiosExecution 1 called requestState world world [] :=
    bios_execution_base_steps (.succ first (.zero _)) world
  have run : SectorLisp.X86.BiosExecution (1+(witness.firmwareCount+2)) called
      (iretData witness.exited) world witness.after
      [.teletype witness.request] := by
    simpa only [List.nil_append] using
      bios_execution_append cpu serviced.2.2.1
  have post := serviced.2.2.2
  have preserved := put_char_bios_caller_word requestLayout post
    (offset := called.regs .sp)
    (by rw [requestSp]; omega) stackBound
  have requestWord : loadWord requestState .ss (called.regs .sp) =
      loadWord called .ss (called.regs .sp) := by
    unfold loadWord read16
    rw [requestSegments,requestFrame.2.2.1]
  dsimp only
  refine ⟨bios_execution_steps run,run,bios_execution_observed run,post,?_⟩
  rw [post.stack,requestSp]
  exact preserved.trans requestWord

private theorem runtimeOriginalWindow_putChar_site_step {image : Image}
    {machine : State} (loaded : RuntimeOriginalWindowLoaded image machine 149 10)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (site : PutCharSite) (skip : Nat)
    (offset : putCharSiteOffset site = 149+skip)
    (fits : skip+putCharSiteLength site ≤ 10)
    (entry : machine.ip = BitVec.ofNat 16 (putCharSiteOffset site)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false (putCharSiteInstruction site)
        (putCharSiteLength site) machine) := by
  have localWindow := loaded.subwindow (skip := skip)
    (kept := putCharSiteLength site) fits
  have localEntry : machine.ip = BitVec.ofNat 16 (149+skip) := by
    simpa [offset] using entry
  have consumed := fetch_runtimeOriginalWindow_prefix localWindow cs localEntry
    (by cases site <;> decide) (by rw [Binary.size]; omega)
  have decoded := put_char_trace_certificate site
    ((fetch machine).drop (putCharSiteLength site))
  rw [offset] at decoded
  rw [← consumed,List.take_append_drop] at decoded
  exact ⟨false,by
    simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

private theorem RuntimeOriginalWindowLoaded.afterPutCharCompare {image : Image}
    {machine : State} (loaded : RuntimeOriginalWindowLoaded image machine 149 10) :
    RuntimeOriginalWindowLoaded image (putCharCompare machine) 149 10 := by
  intro i inside
  rw [show (putCharCompare machine).memory=machine.memory by
    change (byteAluData _ .cmp .al _).memory=machine.memory
    rw [byteAlu_memory]
    rfl]
  exact loaded i inside

private theorem fullImage_put_char_dispatch_frame (machine : State) :
    (putCharDispatch machine).memory=machine.memory ∧
    (putCharDispatch machine).segments=machine.segments ∧
    (putCharDispatch machine).regs=machine.regs := by
  have compareMemory : (putCharCompare machine).memory=machine.memory := by
    change (byteAluData _ .cmp .al _).memory=machine.memory
    rw [byteAlu_memory]
    rfl
  have compareSegments : (putCharCompare machine).segments=machine.segments := by
    change (byteAluData _ .cmp .al _).segments=machine.segments
    rw [byteAlu_segments]
    rfl
  have compareRegs : (putCharCompare machine).regs=machine.regs := by
    change (byteAluData _ .cmp .al _).regs=machine.regs
    rw [byte_cmp_registers]
    rfl
  by_cases taken : conditionHolds (putCharCompare machine).flags .equal=true
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]

private theorem fullImage_put_char_zero (st : State) :
    (putCharCompare st).flags.zero = true ↔
      readByteReg st .al = BitVec.ofNat 8 13 := by
  change ((readByteReg st .al-BitVec.ofNat 8 13) == 0) = true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have bound := (readByteReg st .al).isLt
    simp only [BitVec.toNat_sub,show (BitVec.ofNat 8 13).toNat=13 from by decide,
      show (0 : Byte).toNat=0 from by decide] at numeric ⊢
    omega
  · intro equal
    rw [equal]
    decide

private theorem RuntimeOriginalWindowLoaded.afterPutCharDispatch {image : Image}
    {machine : State} (loaded : RuntimeOriginalWindowLoaded image machine 149 10) :
    RuntimeOriginalWindowLoaded image (putCharDispatch machine) 149 10 := by
  intro i inside
  rw [(fullImage_put_char_dispatch_frame machine).1]
  exact loaded i inside

private theorem RuntimeOriginalWindowLoaded.afterPutCharExchange {image : Image}
    {machine : State} (loaded : RuntimeOriginalWindowLoaded image machine 149 10) :
    RuntimeOriginalWindowLoaded image (putCharExchange machine) 149 10 := by
  intro i inside
  rw [show (putCharExchange machine).memory=(putCharDispatch machine).memory by
    simp only [putCharExchange,SectorLisp.X86.execute,setIp,setReg]]
  exact loaded.afterPutCharDispatch i inside

private theorem runtimeOriginalWindow_raw147_lf_step {image : Image}
    {machine : State} (loaded : RuntimeOriginalWindowLoaded image machine 147 12)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 147) (auxiliary : Bool) :
    RuntimeCore.Step machine (putLfState auxiliary machine) := by
  have localWindow := loaded.subwindow (skip := 0) (kept := 2) (by decide)
  have consumed := fetch_runtimeOriginalWindow_prefix localWindow cs entry
    (by decide) (by rw [Binary.size]; decide)
  have decoded : RuntimeCore.decode
      ((List.range 2).map (fun i => binaryByte (147+i)) ++
        (fetch machine).drop 2) =
      some (.base (.xorByteImmediate .al (BitVec.ofNat 8 7)),2) := by
    rfl
  rw [← consumed,List.take_append_drop] at decoded
  refine ⟨auxiliary,?_⟩
  unfold RuntimeCore.stepWithAuxiliary
  rw [decoded]
  rfl

/-- The carriage-return branch is not discarded: the actual CMP153 and
    taken JE155 reach raw147, where XOR AL,7 constructs LF10 and returns to
    raw149.  All three CPU edges preserve the patched-runtime view. -/
theorem fullCompile_raw149_cr_to_lf {text : String} {image : Image}
    {afterBios : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image afterBios)
    (cs : afterBios.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : afterBios.ip = BitVec.ofNat 16 153)
    (cr : readByteReg afterBios .al = BitVec.ofNat 8 13)
    (auxiliary : Bool) :
    let lf := putLfState auxiliary (putCharDispatch afterBios)
    ArchitectureCore.Steps 3 afterBios lf ∧
    SectorLisp.X86.BiosExecution 3 afterBios lf world world [] ∧
    RuntimePatchesLoaded image lf ∧
    lf.ip = BitVec.ofNat 16 149 ∧
    readByteReg lf .al = BitVec.ofNat 8 10 ∧
    lf.regs .sp = afterBios.regs .sp ∧
    lf.segments = afterBios.segments := by
  let lf := putLfState auxiliary (putCharDispatch afterBios)
  have window := fullCompile_raw147_returnWindow compiled runtime
  have tailWindow : RuntimeOriginalWindowLoaded image afterBios 149 10 :=
    window.subwindow (skip := 2) (kept := 10) (by decide)
  have compareStep := runtimeOriginalWindow_putChar_site_step tailWindow cs
    .compare 4 (by decide) (by decide) entry
  have compareWindow := tailWindow.afterPutCharCompare
  have compareIp : (putCharCompare afterBios).ip = BitVec.ofNat 16 155 := by
    change afterBios.ip+2=155
    rw [entry]
    rfl
  have compareCs : (putCharCompare afterBios).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change (byteAluData _ .cmp .al _).segments .cs = _
    rw [byteAlu_segments]
    exact cs
  have branchStep := runtimeOriginalWindow_putChar_site_step compareWindow
    compareCs .branch 6 (by decide) (by decide) compareIp
  have dispatchIp : (putCharDispatch afterBios).ip = BitVec.ofNat 16 147 := by
    have zero : (putCharCompare afterBios).flags.zero=true :=
      (fullImage_put_char_zero afterBios).2 cr
    unfold putCharDispatch
    simp [SectorLisp.X86.execute,conditionHolds,zero,setIp,compareIp]
    rfl
  have dispatchFrame := fullImage_put_char_dispatch_frame afterBios
  have dispatchCs : (putCharDispatch afterBios).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [dispatchFrame.2.1]
    exact cs
  have dispatchWindow : RuntimeOriginalWindowLoaded image
      (putCharDispatch afterBios) 147 12 := by
    intro i inside
    rw [dispatchFrame.1]
    exact window i inside
  have lfStep := runtimeOriginalWindow_raw147_lf_step dispatchWindow
    dispatchCs dispatchIp auxiliary
  have runtimeSteps : RuntimeCore.Steps 3 afterBios lf :=
    .succ compareStep (.succ branchStep (.succ lfStep (.zero _)))
  have lfFrame := put_lf_frame (putCharDispatch afterBios) auxiliary
  have runtimeLf : RuntimePatchesLoaded image lf := by
    intro offset byte member
    dsimp [lf]
    rw [lfFrame.1,dispatchFrame.1]
    exact runtime offset byte member
  have lfIp : lf.ip = BitVec.ofNat 16 149 := by
    change (putCharDispatch afterBios).ip+2=149
    rw [dispatchIp]
    rfl
  have lfCr : readByteReg (putCharDispatch afterBios) .al =
      BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [dispatchFrame.2.2]
    exact cr
  have lfChar := (put_lf_character auxiliary lfCr).1
  have lfSp : lf.regs .sp = afterBios.regs .sp := by
    dsimp [lf]
    exact (lfFrame.2.2.1 .sp (by decide)).trans
      (congrFun dispatchFrame.2.2 .sp)
  have lfSegments : lf.segments = afterBios.segments := by
    dsimp [lf]
    exact lfFrame.2.1.trans dispatchFrame.2.1
  exact ⟨ArchitectureCore.base_steps_lift runtimeSteps,
    bios_execution_base_steps runtimeSteps world,runtimeLf,lfIp,lfChar,
    lfSp,lfSegments⟩

/-- For a non-CR character the actual full-image suffix executes CMP153,
    JE155 (not taken), XCHG157 and RET158.  The RET consumes the return word
    already proved for the relocated CALL; CR remains the separate PutLf path. -/
theorem fullCompile_raw149_nonCr_return {text : String} {image : Image}
    {afterBios : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image afterBios)
    (cs : afterBios.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : afterBios.ip = BitVec.ofNat 16 153)
    (notCr : readByteReg afterBios .al ≠ BitVec.ofNat 8 13) :
    ArchitectureCore.Steps 4 afterBios (putCharReturn afterBios) ∧
    SectorLisp.X86.BiosExecution 4 afterBios (putCharReturn afterBios)
      world world [] ∧
    (putCharReturn afterBios).ip =
      loadWord afterBios .ss (afterBios.regs .sp) ∧
    (putCharReturn afterBios).regs .sp = afterBios.regs .sp+2 := by
  have window := fullCompile_raw149_returnWindow compiled runtime
  have compareStep := runtimeOriginalWindow_putChar_site_step window cs
    .compare 4 (by decide) (by decide) entry
  have compareWindow := window.afterPutCharCompare
  have compareIp : (putCharCompare afterBios).ip = BitVec.ofNat 16 155 := by
    change afterBios.ip+2=155
    rw [entry]
    rfl
  have compareCs : (putCharCompare afterBios).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    have frame : (putCharCompare afterBios).segments=afterBios.segments := by
      change (byteAluData _ .cmp .al _).segments=afterBios.segments
      rw [byteAlu_segments]
      rfl
    rw [frame]
    exact cs
  have branchStep := runtimeOriginalWindow_putChar_site_step compareWindow
    compareCs .branch 6 (by decide) (by decide) compareIp
  have dispatchWindow := window.afterPutCharDispatch
  have dispatchIp : (putCharDispatch afterBios).ip = BitVec.ofNat 16 157 := by
    have target : (putCharDispatch afterBios).ip =
        if readByteReg afterBios .al = BitVec.ofNat 8 13 then 147 else 157 := by
      by_cases equal : readByteReg afterBios .al = BitVec.ofNat 8 13
      · exact False.elim (notCr equal)
      · have zero : (putCharCompare afterBios).flags.zero=false := by
          cases observed : (putCharCompare afterBios).flags.zero with
          | false => rfl
          | true => exact False.elim (equal ((fullImage_put_char_zero afterBios).mp observed))
        unfold putCharDispatch
        simp [SectorLisp.X86.execute,conditionHolds,zero,setIp,equal,compareIp]
    simpa [notCr] using target
  have dispatchCs : (putCharDispatch afterBios).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [(fullImage_put_char_dispatch_frame afterBios).2.1]
    exact cs
  have exchangeStep := runtimeOriginalWindow_putChar_site_step dispatchWindow
    dispatchCs .exchange 8 (by decide) (by decide) dispatchIp
  have exchangeWindow := window.afterPutCharExchange
  have exchangeIp : (putCharExchange afterBios).ip = BitVec.ofNat 16 158 := by
    change (putCharDispatch afterBios).ip+1=158
    rw [dispatchIp]
    rfl
  have exchangeCs : (putCharExchange afterBios).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change (putCharDispatch afterBios).segments .cs = _
    exact dispatchCs
  have returnStep := runtimeOriginalWindow_putChar_site_step exchangeWindow
    exchangeCs .returned 9 (by decide) (by decide) exchangeIp
  have runtimeSteps : RuntimeCore.Steps 4 afterBios (putCharReturn afterBios) :=
    .succ compareStep (.succ branchStep (.succ exchangeStep
      (.succ returnStep (.zero _))))
  have architecture := ArchitectureCore.base_steps_lift runtimeSteps
  have dispatchMemory := (fullImage_put_char_dispatch_frame afterBios).1
  have dispatchSegments := (fullImage_put_char_dispatch_frame afterBios).2.1
  have dispatchRegs := (fullImage_put_char_dispatch_frame afterBios).2.2
  have exchangeMemory : (putCharExchange afterBios).memory=afterBios.memory := by
    simp only [putCharExchange,SectorLisp.X86.execute,setIp,setReg]
    exact dispatchMemory
  have exchangeSegments : (putCharExchange afterBios).segments=afterBios.segments := by
    simp only [putCharExchange,SectorLisp.X86.execute,setIp,setReg]
    exact dispatchSegments
  have exchangeSp : (putCharExchange afterBios).regs .sp=afterBios.regs .sp := by
    simp only [putCharExchange,SectorLisp.X86.execute,setIp,setReg]
    rw [dispatchRegs]
    rfl
  have returned : (putCharReturn afterBios).ip =
      loadWord afterBios .ss (afterBios.regs .sp) := by
    change loadWord (putCharExchange afterBios) .ss
      ((putCharExchange afterBios).regs .sp)=_
    unfold loadWord
    rw [exchangeMemory,exchangeSegments,exchangeSp]
  have stack : (putCharReturn afterBios).regs .sp=afterBios.regs .sp+2 := by
    change (putCharExchange afterBios).regs .sp+2=afterBios.regs .sp+2
    rw [exchangeSp]
  exact ⟨architecture,bios_execution_base_steps runtimeSteps world,returned,stack⟩

/-- The selected full-image teletype service composes directly with the
    non-CR raw153 suffix.  Its singleton event remains ordered, and RET uses
    the near-CALL word that the firmware frame preserved. -/
theorem fullCompile_raw149_teletype_nonCr_return {text : String} {image : Image}
    {called : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image called)
    (cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : called.ip = BitVec.ofNat 16 149)
    (layout : InterruptLayout called)
    (stackBound : (called.regs .sp).toNat+1 < 32768)
    (witness : TeletypeFirmwareWitness (putCharRequestState called) world)
    (frame : FullImageTeletypeFirmwareFrame image
      (putCharRequestState called) witness.exited witness.image)
    (notCr : readByteReg (iretData witness.exited) .al ≠ BitVec.ofNat 8 13) :
    let afterBios := iretData witness.exited
    let returned := putCharReturn afterBios
    ArchitectureCore.Steps (1+(witness.firmwareCount+2)+4) called returned ∧
    SectorLisp.X86.BiosExecution (1+(witness.firmwareCount+2)+4)
      called returned world witness.after [.teletype witness.request] ∧
    observeBiosEvents world [.teletype witness.request] = some witness.after ∧
    returned.ip = loadWord called .ss (called.regs .sp) ∧
    returned.regs .sp = called.regs .sp+2 := by
  let requestState := putCharRequestState called
  let afterBios := iretData witness.exited
  let returned := putCharReturn afterBios
  have prefixRun := fullCompile_raw149_teletype_prefix compiled runtime cs entry
    layout stackBound witness
  dsimp only at prefixRun
  have requestFrame := put_char_request_frame called
  have requestSp : requestState.regs .sp = called.regs .sp :=
    requestFrame.2.2.2.2.2 .sp (by decide)
  have requestSegments : requestState.segments = called.segments :=
    requestFrame.2.2.2.1
  have requestLayout : InterruptLayout requestState :=
    ⟨(congrFun requestSegments .ss).trans layout.ss,
      by rw [requestSp]; exact layout.lower,
      by rw [requestSp]; exact layout.upper⟩
  have requestRuntime : RuntimePatchesLoaded image requestState := by
    intro offset byte member
    rw [show requestState.memory=called.memory by
      exact requestFrame.2.2.1]
    exact runtime offset byte member
  have afterRuntime : RuntimePatchesLoaded image afterBios := by
    exact requestRuntime.fullImage_teletype_iret compiled requestLayout frame
  have post := prefixRun.2.2.2.1
  have afterCs : afterBios.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [post.segments,requestSegments]
    exact cs
  have afterEntry : afterBios.ip = BitVec.ofNat 16 153 := by
    exact post.entry
  have tail := fullCompile_raw149_nonCr_return compiled afterRuntime afterCs
    afterEntry notCr (world := witness.after)
  have run := bios_execution_append prefixRun.2.1 tail.2.1
  have returnedWord : returned.ip = loadWord called .ss (called.regs .sp) := by
    exact tail.2.2.1.trans prefixRun.2.2.2.2
  have returnedSp : returned.regs .sp = called.regs .sp+2 := by
    rw [tail.2.2.2,post.stack,requestSp]
  dsimp only
  refine ⟨?_,?_,prefixRun.2.2.1,returnedWord,returnedSp⟩
  · simpa only [Nat.add_assoc] using bios_execution_steps run
  · simpa only [Nat.add_assoc,List.append_nil] using run

/-- A carriage return uses two independent, finite firmware witnesses.  The
    first service emits CR, the actual raw153 branch constructs LF at raw149,
    and the second service emits LF before the ordinary non-CR suffix returns
    through the original near-CALL word. -/
theorem fullCompile_raw149_teletype_crlf_return {text : String} {image : Image}
    {called : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image called)
    (cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : called.ip = BitVec.ofNat 16 149)
    (layout : InterruptLayout called)
    (stackBound : (called.regs .sp).toNat+1 < 32768)
    (cr : readByteReg called .al = BitVec.ofNat 8 13)
    (auxiliary : Bool)
    (first : TeletypeFirmwareWitness (putCharRequestState called) world)
    (firstFrame : FullImageTeletypeFirmwareFrame image
      (putCharRequestState called) first.exited first.image)
    (second : TeletypeFirmwareWitness
      (putCharRequestState
        (putLfState auxiliary (putCharDispatch (iretData first.exited))))
      first.after)
    (secondFrame : FullImageTeletypeFirmwareFrame image
      (putCharRequestState
        (putLfState auxiliary (putCharDispatch (iretData first.exited))))
      second.exited second.image) :
    let firstAfter := iretData first.exited
    let lf := putLfState auxiliary (putCharDispatch firstAfter)
    let secondAfter := iretData second.exited
    let returned := putCharReturn secondAfter
    ArchitectureCore.Steps (first.firmwareCount+second.firmwareCount+13)
      called returned ∧
    SectorLisp.X86.BiosExecution
      (first.firmwareCount+second.firmwareCount+13)
      called returned world second.after
      [.teletype first.request,.teletype second.request] ∧
    observeBiosEvents world
      [.teletype first.request,.teletype second.request] = some second.after ∧
    first.request.character = BitVec.ofNat 8 13 ∧
    second.request.character = BitVec.ofNat 8 10 ∧
    returned.ip = loadWord called .ss (called.regs .sp) ∧
    returned.regs .sp = called.regs .sp+2 := by
  let firstRequest := putCharRequestState called
  let firstAfter := iretData first.exited
  let lf := putLfState auxiliary (putCharDispatch firstAfter)
  let secondRequest := putCharRequestState lf
  let secondAfter := iretData second.exited
  let returned := putCharReturn secondAfter
  have firstRun := fullCompile_raw149_teletype_prefix compiled runtime cs entry
    layout stackBound first
  dsimp only at firstRun
  obtain ⟨firstCpu,firstBios,firstObserved,firstPost,firstWord⟩ := firstRun
  have firstRequestFrame := put_char_request_frame called
  have firstRequestSp : firstRequest.regs .sp = called.regs .sp :=
    firstRequestFrame.2.2.2.2.2 .sp (by decide)
  have firstRequestSegments : firstRequest.segments = called.segments :=
    firstRequestFrame.2.2.2.1
  have firstRequestLayout : InterruptLayout firstRequest :=
    ⟨(congrFun firstRequestSegments .ss).trans layout.ss,
      by rw [firstRequestSp]; exact layout.lower,
      by rw [firstRequestSp]; exact layout.upper⟩
  have firstRequestRuntime : RuntimePatchesLoaded image firstRequest := by
    intro offset byte member
    rw [show firstRequest.memory=called.memory by exact firstRequestFrame.2.2.1]
    exact runtime offset byte member
  have firstRuntime : RuntimePatchesLoaded image firstAfter :=
    firstRequestRuntime.fullImage_teletype_iret compiled firstRequestLayout firstFrame
  have firstCs : firstAfter.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [firstPost.segments,firstRequestSegments]
    exact cs
  have firstEntry : firstAfter.ip = BitVec.ofNat 16 153 := firstPost.entry
  have requestCharacter : teletypeRequest firstRequest = teletypeRequest called :=
    firstRequestFrame.2.1
  have firstCr : readByteReg firstAfter .al = BitVec.ofNat 8 13 := by
    have low := congrArg TeletypeRequest.character requestCharacter
    change readByteReg firstRequest .al = readByteReg called .al at low
    have afterLow : readByteReg firstAfter .al = readByteReg firstRequest .al := by
      unfold readByteReg
      rw [firstPost.registers]
    exact afterLow.trans (low.trans cr)
  have firstRequestCr : first.request.character = BitVec.ofNat 8 13 := by
    have request := congrArg TeletypeRequest.character firstPost.request
    exact request.trans ((congrArg TeletypeRequest.character requestCharacter).trans cr)
  obtain ⟨crCpu,crBios,lfRuntime,lfIp,lfCharacter,lfSp,lfSegments⟩ :=
    fullCompile_raw149_cr_to_lf compiled firstRuntime firstCs firstEntry firstCr
      auxiliary (world := first.after)
  have firstAfterSp : firstAfter.regs .sp = called.regs .sp := by
    exact firstPost.stack.trans firstRequestSp
  have lfSpCalled : lf.regs .sp = called.regs .sp :=
    lfSp.trans firstAfterSp
  have lfSegmentsCalled : lf.segments = called.segments :=
    lfSegments.trans (firstPost.segments.trans firstRequestSegments)
  have lfCs : lf.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [lfSegmentsCalled]
    exact cs
  have lfLayout : InterruptLayout lf :=
    ⟨(congrFun lfSegmentsCalled .ss).trans layout.ss,
      by rw [lfSpCalled]; exact layout.lower,
      by rw [lfSpCalled]; exact layout.upper⟩
  have lfBound : (lf.regs .sp).toNat+1 < 32768 := by
    rw [lfSpCalled]
    exact stackBound
  have secondRun := fullCompile_raw149_teletype_prefix compiled lfRuntime lfCs lfIp
    lfLayout lfBound second
  dsimp only at secondRun
  obtain ⟨secondCpu,secondBios,secondObserved,secondPost,secondWord⟩ := secondRun
  have secondRequestFrame := put_char_request_frame lf
  have secondRequestSp : secondRequest.regs .sp = lf.regs .sp :=
    secondRequestFrame.2.2.2.2.2 .sp (by decide)
  have secondRequestSegments : secondRequest.segments = lf.segments :=
    secondRequestFrame.2.2.2.1
  have secondRequestLayout : InterruptLayout secondRequest :=
    ⟨(congrFun secondRequestSegments .ss).trans lfLayout.ss,
      by rw [secondRequestSp]; exact lfLayout.lower,
      by rw [secondRequestSp]; exact lfLayout.upper⟩
  have secondRequestRuntime : RuntimePatchesLoaded image secondRequest := by
    intro offset byte member
    rw [show secondRequest.memory=lf.memory by exact secondRequestFrame.2.2.1]
    exact lfRuntime offset byte member
  have secondRuntime : RuntimePatchesLoaded image secondAfter :=
    secondRequestRuntime.fullImage_teletype_iret compiled secondRequestLayout secondFrame
  have secondCs : secondAfter.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [secondPost.segments,secondRequestSegments]
    exact lfCs
  have secondEntry : secondAfter.ip = BitVec.ofNat 16 153 := secondPost.entry
  have secondRequestCharacter : teletypeRequest secondRequest = teletypeRequest lf :=
    secondRequestFrame.2.1
  have secondLf : readByteReg secondAfter .al = BitVec.ofNat 8 10 := by
    have low := congrArg TeletypeRequest.character secondRequestCharacter
    change readByteReg secondRequest .al = readByteReg lf .al at low
    have afterLow : readByteReg secondAfter .al = readByteReg secondRequest .al := by
      unfold readByteReg
      rw [secondPost.registers]
    exact afterLow.trans (low.trans lfCharacter)
  have secondRequestLf : second.request.character = BitVec.ofNat 8 10 := by
    have request := congrArg TeletypeRequest.character secondPost.request
    exact request.trans
      ((congrArg TeletypeRequest.character secondRequestCharacter).trans lfCharacter)
  have secondNotCr : readByteReg secondAfter .al ≠ BitVec.ofNat 8 13 := by
    rw [secondLf]
    decide
  obtain ⟨tailCpu,tailBios,tailIp,tailSp⟩ :=
    fullCompile_raw149_nonCr_return compiled secondRuntime secondCs secondEntry
      secondNotCr (world := second.after)
  have firstThenCr := bios_execution_append firstBios crBios
  have throughSecond := bios_execution_append firstThenCr secondBios
  have wholeRaw := bios_execution_append throughSecond tailBios
  have whole : SectorLisp.X86.BiosExecution
      (first.firmwareCount+second.firmwareCount+13)
      called returned world second.after
      [.teletype first.request,.teletype second.request] := by
    have countEq :
        1+(first.firmwareCount+2)+3+(1+(second.firmwareCount+2))+4 =
          first.firmwareCount+second.firmwareCount+13 := by omega
    rw [← countEq]
    simpa only [List.cons_append,List.nil_append,List.append_nil] using wholeRaw
  have lfMemory : lf.memory = firstAfter.memory := by
    dsimp [lf]
    rw [(put_lf_frame (putCharDispatch firstAfter) auxiliary).1,
      (fullImage_put_char_dispatch_frame firstAfter).1]
  have lfLoadWord : loadWord lf .ss (lf.regs .sp) =
      loadWord firstAfter .ss (firstAfter.regs .sp) := by
    unfold loadWord
    rw [lfMemory,lfSegments,lfSp]
  have returnedWord : returned.ip = loadWord called .ss (called.regs .sp) := by
    exact tailIp.trans (secondWord.trans (lfLoadWord.trans firstWord))
  have returnedSp : returned.regs .sp = called.regs .sp+2 := by
    rw [tailSp,secondPost.stack,secondRequestSp,lfSpCalled]
  dsimp only [firstAfter,lf,secondAfter,returned]
  exact ⟨bios_execution_steps whole,whole,bios_execution_observed whole,
    firstRequestCr,secondRequestLf,returnedWord,returnedSp⟩

/-- Typed bridge from the actual compiler label21 keyboard call to the
    original raw149 echo body.  Unlike the earlier event-only boundary, this
    publishes the serviced ASCII byte, the patched-runtime frame and the real
    near-CALL word needed by either echo branch. -/
structure FullImageGetTokenKeyboardCallerPost (image : Image) (machine called : State)
    (world after : BiosWorld) (key : BiosKey) (target keyboardCount : Nat) : Prop where
  run : SectorLisp.X86.BiosExecution keyboardCount machine called world after
    [.keyboard key]
  runtime : RuntimePatchesLoaded image called
  cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment
  entry : called.ip = BitVec.ofNat 16 149
  character : readByteReg called .al = key.ascii
  returnWord : loadWord called .ss (called.regs .sp) = BitVec.ofNat 16 (target+9)

private theorem codeBytesLoaded_keyboardCleared {image : Image} {machine : State}
    (loaded : CodeBytesLoaded image machine) :
    CodeBytesLoaded image (fullImageGetTokenKeyboardCleared machine) := by
  intro i byte selected
  simpa [fullImageGetTokenKeyboardCleared,nativeGetTokenClearInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg,
    (wordXorData_auxiliary machine .ax (machine.regs .ax) false false).2.1] using
      loaded i byte selected

private theorem runtimePatchesLoaded_keyboardCleared {image : Image} {machine : State}
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimePatchesLoaded image (fullImageGetTokenKeyboardCleared machine) := by
  intro offset byte member
  simpa [fullImageGetTokenKeyboardCleared,nativeGetTokenClearInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg,
    (wordXorData_auxiliary machine .ax (machine.regs .ax) false false).2.1] using
      loaded offset byte member

theorem fullCompile_getToken_keyboard_raw149_caller {text : String} {image : Image}
    {machine : State} {world : BiosWorld} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 target)
    (found : lookupLabel image.labels 21 = .ok target)
    (keyboard : KeyboardFirmwareWitness
      (fullImageGetTokenKeyboardCleared machine) world)
    (layout : InterruptLayout (fullImageGetTokenKeyboardCleared machine))
    (frame : FullImageKeyboardFirmwareFrame image
      (fullImageGetTokenKeyboardCleared machine) keyboard.exited keyboard.image)
    (ss : (fullImageGetTokenKeyboardCleared machine).segments .ss = 0x7c0)
    (callUpper :
      ((fullImageGetTokenKeyboardCached (iretData keyboard.exited)).regs .sp-2).toNat+1 <
        32768) :
    let preCall := fullImageGetTokenKeyboardCached (iretData keyboard.exited)
    let called := fullImageGetTokenRawCalled preCall target 149
    FullImageGetTokenKeyboardCallerPost image machine called world keyboard.after
      keyboard.key target (keyboard.firmwareCount+5) := by
  let cleared := fullImageGetTokenKeyboardCleared machine
  let returned := iretData keyboard.exited
  let preCall := fullImageGetTokenKeyboardCached returned
  let called := fullImageGetTokenRawCalled preCall target 149
  obtain ⟨actualTarget,rawTarget,actualFound,rawFound,baseBound,window⟩ :=
    fullCompile_nativeGetTokenKeyboardCallCode compiled
  have targetEq : actualTarget = target := by
    rw [found] at actualFound
    injection actualFound with same
    exact same.symm
  subst actualTarget
  have rawExact := fullCompile_rawLabel149 compiled
  have rawEq : rawTarget = 149 := by
    rw [rawExact] at rawFound
    injection rawFound with same
    exact same.symm
  subst rawTarget
  have loaded := nativeGetTokenKeyboardCallLoaded_of_code baseBound window code
  have clearedCs : cleared.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    simpa [cleared,fullImageGetTokenKeyboardCleared,nativeGetTokenClearInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,readOperand,setIp,setReg,
      (wordXorData_auxiliary machine .ax (machine.regs .ax) false false).2.2.1]
      using cs
  have clearedIp : cleared.ip = BitVec.ofNat 16 (target+2) := by
    simp [cleared,fullImageGetTokenKeyboardCleared,nativeGetTokenClearInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,readOperand,setIp,setReg,entry,BitVec.ofNat_add_ofNat]
  have b2 := loaded 2 (BitVec.ofNat 8 0xcd) (by
    simp [relativeBytes,wordBytes])
  have b3 := loaded 3 (BitVec.ofNat 8 0x16) (by
    simp [relativeBytes,wordBytes])
  have fetched : (fetch cleared).take 2 = [0xcd,0x16] := by
    unfold fetch
    rw [← List.map_take]
    have range : (List.range 6).take 2 = [0,1] := by decide
    rw [range]
    simp only [List.map_cons,List.map_nil]
    rw [clearedCs,clearedIp]
    have a0 : BitVec.ofNat 16 (target+2)+BitVec.ofNat 16 0 =
        BitVec.ofNat 16 (target+2) := by simp
    have a1 : BitVec.ofNat 16 (target+2)+BitVec.ofNat 16 1 =
        BitVec.ofNat 16 (target+3) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 1
    rw [a0,a1]
    have memoryEq (offset : Address) : cleared.memory offset = machine.memory offset := by
      simpa [cleared,fullImageGetTokenKeyboardCleared,nativeGetTokenClearInstruction,
        RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,writeOperand,readOperand,setIp,setReg] using
        congrFun
          (wordXorData_auxiliary machine .ax (machine.regs .ax) false false).2.1
          offset
    rw [memoryEq,memoryEq]
    simp only [b2,b3,BitVec.toNat_ofNat]
  have decoded : ArchitectureCore.decode (fetch cleared) =
      some (.interrupt (BitVec.ofNat 8 22),2) := by
    have certificate : ArchitectureCore.decode
        ([0xcd,0x16] ++ (fetch cleared).drop 2) =
        some (.interrupt (BitVec.ofNat 8 22),2) := by rfl
    rwa [← fetched,List.take_append_drop] at certificate
  have call : BiosMachineCall (keyboard.firmwareCount+2) cleared returned world
      keyboard.after (.keyboard keyboard.key) :=
    .run decoded keyboard.valid keyboard.firmware keyboard.returned
      keyboard.service rfl
  obtain ⟨clearTarget,clearFound,clearBound,clearWindow⟩ :=
    fullCompile_nativeGetTokenKeyboardCode compiled
  have clearTargetEq : clearTarget = target := by
    rw [found] at clearFound
    injection clearFound with same
    exact same.symm
  subst clearTarget
  have clearLoaded :=
    nativeGetTokenKeyboardLoaded_of_code clearBound clearWindow code
  have clearStep := nativeGetToken_clear_step
    clearLoaded cs entry
  have keyboardRun : SectorLisp.X86.BiosExecution (keyboard.firmwareCount+3)
      machine returned world
      keyboard.after [.keyboard keyboard.key] := by
    have serviced : SectorLisp.X86.BiosExecution (keyboard.firmwareCount+2)
        cleared returned world
        keyboard.after [.keyboard keyboard.key] :=
      by
        simpa using (SectorLisp.X86.BiosExecution.service call
          (SectorLisp.X86.BiosExecution.zero returned keyboard.after))
    have raw := SectorLisp.X86.BiosExecution.cpu
      (ArchitectureCore.base_step_restrict
        (by
          have fetched := fetch_nativeGetToken_clear clearLoaded cs entry
          have certificate : RuntimeCore.decode
              ([0x31,0xc0] ++ (fetch machine).drop 2) =
                some (nativeGetTokenClearInstruction,2) := by rfl
          rwa [← fetched,List.take_append_drop] at certificate)
        clearStep)
      serviced
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using raw
  have clearedCode := codeBytesLoaded_keyboardCleared code
  have calledPost := fullCompile_getToken_postBios_raw149_post compiled clearedCode layout
    frame clearedCs
  obtain ⟨postTarget,postFound,_,post⟩ := calledPost
  have postEq : postTarget = target := by
    rw [found] at postFound
    injection postFound with same
    exact same.symm
  subst postTarget
  have postFacts := post clearedIp
  dsimp only at postFacts
  obtain ⟨middleSteps,calledIp,_,calledWord⟩ := postFacts
  have clearedRuntime := runtimePatchesLoaded_keyboardCleared runtime
  have calledRuntimeProof := fullCompile_getToken_postBios_raw149_runtime compiled
    clearedRuntime layout frame ss callUpper
  obtain ⟨runtimeTarget,runtimeFound,_,calledRuntime⟩ := calledRuntimeProof
  have runtimeEq : runtimeTarget = target := by
    rw [found] at runtimeFound
    injection runtimeFound with same
    exact same.symm
  subst runtimeTarget
  have returnedCode := clearedCode.fullImage_keyboard_iret compiled layout frame
  have returnedLoaded := nativeGetTokenKeyboardCallLoaded_of_code baseBound window returnedCode
  have returnedIp : returned.ip = BitVec.ofNat 16 (target+4) := by
    have control := bios_iret_return layout (BitVec.ofNat 8 22) 2 keyboard.image
      frame.toKeyboardFirmwareFrame.returned
    rw [control.1,clearedIp]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  have returnedCs : returned.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    have control := bios_iret_return layout (BitVec.ofNat 8 22) 2 keyboard.image
      frame.toKeyboardFirmwareFrame.returned
    exact control.2.1.trans clearedCs
  have cacheStep := nativeGetToken_cache_step returnedLoaded returnedCs returnedIp
  have preCallLoaded : NativeGetTokenKeyboardCallLoaded image preCall target 149 := by
    intro i byte selected
    simpa [preCall,fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,readOperand,setIp,setReg] using returnedLoaded i byte selected
  have preCallCs : preCall.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    simpa [preCall,fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,readOperand,setIp,setReg] using returnedCs
  have preCallIp : preCall.ip = BitVec.ofNat 16 (target+6) := by
    simp [preCall,fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,readOperand,setIp,setReg,returnedIp,BitVec.ofNat_add_ofNat,
      Nat.add_assoc]
  have rawStep := nativeGetToken_raw_call_step preCallLoaded preCallCs preCallIp
  have middleRun : SectorLisp.X86.BiosExecution 2 returned called
      keyboard.after keyboard.after [] := by
    simpa using SectorLisp.X86.bios_execution_base_steps
      (.succ cacheStep.2 (.succ rawStep.2 (.zero called))) keyboard.after
  have wholeRaw := bios_execution_append keyboardRun middleRun
  have whole : SectorLisp.X86.BiosExecution (keyboard.firmwareCount+5)
      machine called world
      keyboard.after [.keyboard keyboard.key] := by
    simpa [Nat.add_assoc] using wholeRaw
  have keyResult := bios_keyboard_iret_result keyboard.service
  have asciiReturned : readByteReg returned .al = keyboard.key.ascii := by
    change BitVec.ofNat 8 ((returned.regs .ax).toNat/1) = keyboard.key.ascii
    rw [keyResult]
    simpa only [Nat.div_one] using bios_key_word_low keyboard.key
  have calledCharacter : readByteReg called .al = keyboard.key.ascii := by
    simpa [called,preCall,fullImageGetTokenRawCalled,
      nativeGetTokenRawCallInstruction,nativeGetTokenRawCallDisplacement,
      fullImageGetTokenKeyboardCached,nativeGetTokenCacheInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      writeOperand,readOperand,setIp,setReg,storeWord,setMemory,readByteReg,
      byteRegWord,byteRegHigh] using
      asciiReturned
  dsimp only
  have calledCs : called.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    simpa [called,fullImageGetTokenRawCalled,nativeGetTokenRawCallInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      setIp,setReg,storeWord,setMemory] using preCallCs
  exact ⟨whole,calledRuntime,calledCs,calledIp,calledCharacter,calledWord⟩

/-- End-to-end non-CR branch contract from the compiler's label21 entry
    through one selected keyboard service, raw149, one selected teletype
    service, and the actual final RET. -/
structure FullImageGetTokenNonCrReturnPost (machine called returned : State)
    (world after : BiosWorld) (key : BiosKey) (request : TeletypeRequest)
    (target count : Nat) : Prop where
  run : SectorLisp.X86.BiosExecution count machine returned world after
    [.keyboard key,.teletype request]
  keyboardCharacter : readByteReg called .al = key.ascii
  echoedCharacter : request.character = key.ascii
  returnIp : returned.ip = BitVec.ofNat 16 (target+9)
  returnSp : returned.regs .sp = called.regs .sp+2

/-- A non-CR keyboard byte selects the singleton echo trace; the branch
    premise is about the serviced key itself, not a successful history. -/
theorem fullCompile_getToken_keyboard_nonCr_return {text : String} {image : Image}
    {machine called : State} {world : BiosWorld} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 target)
    (found : lookupLabel image.labels 21 = .ok target)
    (keyboard : KeyboardFirmwareWitness
      (fullImageGetTokenKeyboardCleared machine) world)
    (keyboardLayout : InterruptLayout (fullImageGetTokenKeyboardCleared machine))
    (keyboardFrame : FullImageKeyboardFirmwareFrame image
      (fullImageGetTokenKeyboardCleared machine) keyboard.exited keyboard.image)
    (ss : (fullImageGetTokenKeyboardCleared machine).segments .ss = 0x7c0)
    (callUpper :
      ((fullImageGetTokenKeyboardCached (iretData keyboard.exited)).regs .sp-2).toNat+1 <
        32768)
    (calledDef : called = fullImageGetTokenRawCalled
      (fullImageGetTokenKeyboardCached (iretData keyboard.exited)) target 149)
    (layout : InterruptLayout called)
    (stackBound : (called.regs .sp).toNat+1 < 32768)
    (echo : TeletypeFirmwareWitness (putCharRequestState called) keyboard.after)
    (echoFrame : FullImageTeletypeFirmwareFrame image
      (putCharRequestState called) echo.exited echo.image)
    (notCr : keyboard.key.ascii ≠ BitVec.ofNat 8 13) :
    let returned := putCharReturn (iretData echo.exited)
    FullImageGetTokenNonCrReturnPost machine called returned world echo.after
      keyboard.key echo.request target (keyboard.firmwareCount+echo.firmwareCount+12) := by
  have caller := fullCompile_getToken_keyboard_raw149_caller compiled code runtime
    cs entry found keyboard keyboardLayout keyboardFrame ss callUpper
  dsimp only at caller
  rw [← calledDef] at caller
  have prefixRun := fullCompile_raw149_teletype_prefix compiled caller.runtime caller.cs
    caller.entry layout stackBound echo
  dsimp only at prefixRun
  have post := prefixRun.2.2.2.1
  have afterCharacter : readByteReg (iretData echo.exited) .al = keyboard.key.ascii :=
    (put_char_trace_character post).trans caller.character
  have afterNotCr : readByteReg (iretData echo.exited) .al ≠ BitVec.ofNat 8 13 := by
    rw [afterCharacter]
    exact notCr
  have suffix := fullCompile_raw149_teletype_nonCr_return compiled caller.runtime
    caller.cs caller.entry layout stackBound echo echoFrame afterNotCr
  dsimp only at suffix
  let returned := putCharReturn (iretData echo.exited)
  have wholeRaw := bios_execution_append caller.run suffix.2.1
  have whole : SectorLisp.X86.BiosExecution
      (keyboard.firmwareCount+echo.firmwareCount+12) machine returned world
      echo.after [.keyboard keyboard.key,.teletype echo.request] := by
    have countEq : (keyboard.firmwareCount+5)+
        (1+(echo.firmwareCount+2)+4) =
          keyboard.firmwareCount+echo.firmwareCount+12 := by omega
    rw [← countEq]
    simpa only [List.cons_append,List.nil_append,List.append_nil] using wholeRaw
  have requestFrame := put_char_request_frame called
  have requestCharacter : teletypeRequest (putCharRequestState called) =
      teletypeRequest called := requestFrame.2.1
  have echoedCharacter : echo.request.character = keyboard.key.ascii := by
    exact (congrArg TeletypeRequest.character post.request).trans
      ((congrArg TeletypeRequest.character requestCharacter).trans caller.character)
  have returnedIp : returned.ip = BitVec.ofNat 16 (target+9) :=
    suffix.2.2.2.1.trans caller.returnWord
  dsimp only
  exact ⟨whole,caller.character,echoedCharacter,returnedIp,suffix.2.2.2.2⟩

/-- End-to-end CR branch contract: the serviced CR causes exactly the ordered
    CR/LF pair before the same real near return completes. -/
structure FullImageGetTokenCrlfReturnPost (machine called returned : State)
    (world after : BiosWorld) (key : BiosKey)
    (first second : TeletypeRequest) (target count : Nat) : Prop where
  run : SectorLisp.X86.BiosExecution count machine returned world after
    [.keyboard key,.teletype first,.teletype second]
  keyboardCharacter : readByteReg called .al = key.ascii
  firstCharacter : first.character = BitVec.ofNat 8 13
  secondCharacter : second.character = BitVec.ofNat 8 10
  returnIp : returned.ip = BitVec.ofNat 16 (target+9)
  returnSp : returned.regs .sp = called.regs .sp+2

theorem fullCompile_getToken_keyboard_crlf_return {text : String} {image : Image}
    {machine called : State} {world : BiosWorld} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 target)
    (found : lookupLabel image.labels 21 = .ok target)
    (keyboard : KeyboardFirmwareWitness
      (fullImageGetTokenKeyboardCleared machine) world)
    (keyboardLayout : InterruptLayout (fullImageGetTokenKeyboardCleared machine))
    (keyboardFrame : FullImageKeyboardFirmwareFrame image
      (fullImageGetTokenKeyboardCleared machine) keyboard.exited keyboard.image)
    (ss : (fullImageGetTokenKeyboardCleared machine).segments .ss = 0x7c0)
    (callUpper :
      ((fullImageGetTokenKeyboardCached (iretData keyboard.exited)).regs .sp-2).toNat+1 <
        32768)
    (calledDef : called = fullImageGetTokenRawCalled
      (fullImageGetTokenKeyboardCached (iretData keyboard.exited)) target 149)
    (layout : InterruptLayout called)
    (stackBound : (called.regs .sp).toNat+1 < 32768)
    (keyCr : keyboard.key.ascii = BitVec.ofNat 8 13)
    (auxiliary : Bool)
    (first : TeletypeFirmwareWitness (putCharRequestState called) keyboard.after)
    (firstFrame : FullImageTeletypeFirmwareFrame image
      (putCharRequestState called) first.exited first.image)
    (second : TeletypeFirmwareWitness
      (putCharRequestState
        (putLfState auxiliary (putCharDispatch (iretData first.exited))))
      first.after)
    (secondFrame : FullImageTeletypeFirmwareFrame image
      (putCharRequestState
        (putLfState auxiliary (putCharDispatch (iretData first.exited))))
      second.exited second.image) :
    let returned := putCharReturn (iretData second.exited)
    FullImageGetTokenCrlfReturnPost machine called returned world second.after
      keyboard.key first.request second.request target
      (keyboard.firmwareCount+first.firmwareCount+second.firmwareCount+18) := by
  have caller := fullCompile_getToken_keyboard_raw149_caller compiled code runtime
    cs entry found keyboard keyboardLayout keyboardFrame ss callUpper
  dsimp only at caller
  rw [← calledDef] at caller
  have calledCr : readByteReg called .al = BitVec.ofNat 8 13 :=
    caller.character.trans keyCr
  have suffix := fullCompile_raw149_teletype_crlf_return compiled caller.runtime
    caller.cs caller.entry layout stackBound calledCr auxiliary first firstFrame
    second secondFrame
  dsimp only at suffix
  let returned := putCharReturn (iretData second.exited)
  have wholeRaw := bios_execution_append caller.run suffix.2.1
  have whole : SectorLisp.X86.BiosExecution
      (keyboard.firmwareCount+first.firmwareCount+second.firmwareCount+18)
      machine returned world second.after
      [.keyboard keyboard.key,.teletype first.request,.teletype second.request] := by
    have countEq : (keyboard.firmwareCount+5)+
        (first.firmwareCount+second.firmwareCount+13) =
          keyboard.firmwareCount+first.firmwareCount+second.firmwareCount+18 := by omega
    rw [← countEq]
    simpa only [List.cons_append,List.nil_append,List.append_nil] using wholeRaw
  have returnedIp : returned.ip = BitVec.ofNat 16 (target+9) :=
    suffix.2.2.2.2.2.1.trans caller.returnWord
  dsimp only
  exact ⟨whole,caller.character,suffix.2.2.2.1,suffix.2.2.2.2.1,
    returnedIp,suffix.2.2.2.2.2.2⟩

/-- The observable echo trace selected by one serviced READ character.  The
    index is the serviced key itself, so the branch is not reconstructed from
    a successful execution history. -/
inductive FullImageGetTokenEchoTrace (key : BiosKey) : List BiosEvent → Prop where
  | nonCr (request : TeletypeRequest)
      (notCr : key.ascii ≠ BitVec.ofNat 8 13)
      (character : request.character = key.ascii) :
      FullImageGetTokenEchoTrace key [.keyboard key,.teletype request]
  | crlf (first second : TeletypeRequest)
      (keyCr : key.ascii = BitVec.ofNat 8 13)
      (firstCharacter : first.character = BitVec.ofNat 8 13)
      (secondCharacter : second.character = BitVec.ofNat 8 10) :
      FullImageGetTokenEchoTrace key
        [.keyboard key,.teletype first,.teletype second]

/-- Environment evidence sufficient to continue raw149 after the keyboard
    byte has been cached.  It is indexed by that byte and by the exact BIOS
    world reached by the keyboard service. -/
inductive FullImageGetTokenEchoPlan (image : Image) (called : State)
    (after : BiosWorld) (key : BiosKey) : Prop where
  | nonCr
      (echo : TeletypeFirmwareWitness (putCharRequestState called) after)
      (echoFrame : FullImageTeletypeFirmwareFrame image
        (putCharRequestState called) echo.exited echo.image)
      (notCr : key.ascii ≠ BitVec.ofNat 8 13) :
      FullImageGetTokenEchoPlan image called after key
  | crlf
      (keyCr : key.ascii = BitVec.ofNat 8 13)
      (auxiliary : Bool)
      (first : TeletypeFirmwareWitness (putCharRequestState called) after)
      (firstFrame : FullImageTeletypeFirmwareFrame image
        (putCharRequestState called) first.exited first.image)
      (second : TeletypeFirmwareWitness
        (putCharRequestState
          (putLfState auxiliary (putCharDispatch (iretData first.exited))))
        first.after)
      (secondFrame : FullImageTeletypeFirmwareFrame image
        (putCharRequestState
          (putLfState auxiliary (putCharDispatch (iretData first.exited))))
        second.exited second.image) :
      FullImageGetTokenEchoPlan image called after key

/-- Character-indexed keyboard/echo continuation: execution returns from
    raw149 to label21+9, inside GetToken. The ordered trace covers this segment;
    neither the GetToken return nor the enclosing READ return is asserted. -/
def FullImageGetTokenProcedureResult (machine called : State)
    (world : BiosWorld) (key : BiosKey) (target : Nat) : Prop :=
  ∃ returned after count events,
    SectorLisp.X86.BiosExecution count machine returned world after events ∧
    FullImageGetTokenEchoTrace key events ∧
    readByteReg called .al = key.ascii ∧
    returned.ip = BitVec.ofNat 16 (target+9) ∧
    returned.regs .sp = called.regs .sp+2

/-- The actual key selects a finite keyboard/echo segment ending at the
    internal CALL149 continuation. Independent firmware evidence supplies the
    environment; concrete keyboard, teletype and raw149 RET execution is derived.
    Native token decisions and the enclosing READ caller remain to be proved. -/
theorem fullCompile_getToken_keyboard_procedure_result
    {text : String} {image : Image} {machine called : State}
    {world : BiosWorld} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine)
    (runtime : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 target)
    (found : lookupLabel image.labels 21 = .ok target)
    (keyboard : KeyboardFirmwareWitness
      (fullImageGetTokenKeyboardCleared machine) world)
    (keyboardLayout : InterruptLayout (fullImageGetTokenKeyboardCleared machine))
    (keyboardFrame : FullImageKeyboardFirmwareFrame image
      (fullImageGetTokenKeyboardCleared machine) keyboard.exited keyboard.image)
    (ss : (fullImageGetTokenKeyboardCleared machine).segments .ss = 0x7c0)
    (callUpper :
      ((fullImageGetTokenKeyboardCached (iretData keyboard.exited)).regs .sp-2).toNat+1 <
        32768)
    (calledDef : called = fullImageGetTokenRawCalled
      (fullImageGetTokenKeyboardCached (iretData keyboard.exited)) target 149)
    (layout : InterruptLayout called)
    (stackBound : (called.regs .sp).toNat+1 < 32768)
    (plan : FullImageGetTokenEchoPlan image called keyboard.after keyboard.key) :
    FullImageGetTokenProcedureResult machine called world keyboard.key target := by
  cases plan with
  | nonCr echo echoFrame notCr =>
      have post := fullCompile_getToken_keyboard_nonCr_return compiled code runtime
        cs entry found keyboard keyboardLayout keyboardFrame ss callUpper
        calledDef layout stackBound echo echoFrame notCr
      dsimp only at post
      exact ⟨putCharReturn (iretData echo.exited),echo.after,
        keyboard.firmwareCount+echo.firmwareCount+12,
        [.keyboard keyboard.key,.teletype echo.request],post.run,
        .nonCr echo.request notCr post.echoedCharacter,post.keyboardCharacter,
        post.returnIp,post.returnSp⟩
  | crlf keyCr auxiliary first firstFrame second secondFrame =>
      have post := fullCompile_getToken_keyboard_crlf_return compiled code runtime
        cs entry found keyboard keyboardLayout keyboardFrame ss callUpper
        calledDef layout stackBound keyCr auxiliary first firstFrame second secondFrame
      dsimp only at post
      exact ⟨putCharReturn (iretData second.exited),second.after,
        keyboard.firmwareCount+first.firmwareCount+second.firmwareCount+18,
        [.keyboard keyboard.key,.teletype first.request,.teletype second.request],
        post.run,.crlf first.request second.request keyCr post.firstCharacter
          post.secondCharacter,post.keyboardCharacter,post.returnIp,post.returnSp⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_label21_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_label21_call_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeGetTokenKeyboardCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeGetTokenKeyboardCallCode
#print axioms SlispCompiler.Correctness.fullCompile_rawLabel149
#print axioms SlispCompiler.Correctness.fullImageGetTokenRawCalled_ip
#print axioms SlispCompiler.Correctness.fullImageGetTokenRawCalled_returnWord
#print axioms SlispCompiler.Correctness.CodeBytesLoaded.fullImage_keyboard_iret
#print axioms SlispCompiler.Correctness.RuntimePatchesLoaded.fullImage_keyboard_iret
#print axioms SlispCompiler.Correctness.RuntimePatchesLoaded.fullImage_teletype_iret
#print axioms SlispCompiler.Correctness.fullCompile_getToken_postBios_cache_rawCall
#print axioms SlispCompiler.Correctness.fullCompile_getToken_postBios_raw149_post
#print axioms SlispCompiler.Correctness.fullCompile_getToken_postBios_raw149_runtime
#print axioms SlispCompiler.Correctness.fullCompile_getToken_label21_keyboard_event
#print axioms SlispCompiler.Correctness.fullCompile_raw149_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_raw149_returnWindow
#print axioms SlispCompiler.Correctness.fullCompile_raw147_returnWindow
#print axioms SlispCompiler.Correctness.runtimeOriginalWindow_raw149_step
#print axioms SlispCompiler.Correctness.fullCompile_raw149_teletype_prefix
#print axioms SlispCompiler.Correctness.fullCompile_raw149_nonCr_return
#print axioms SlispCompiler.Correctness.fullCompile_raw149_cr_to_lf
#print axioms SlispCompiler.Correctness.fullCompile_raw149_teletype_nonCr_return
#print axioms SlispCompiler.Correctness.fullCompile_raw149_teletype_crlf_return
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_raw149_caller
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_nonCr_return
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_crlf_return
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_procedure_result
