import SlispCompiler.Correctness.FullImageEvalEntryConstruction
import SlispCompiler.Correctness.NativeLabelGuard

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def nativeLabel4GuardBytes : List Byte :=
  [BitVec.ofNat 8 0x3b, BitVec.ofNat 8 0x26,
    BitVec.ofNat 8 0xfc, BitVec.ofNat 8 0xff]

/-- Minimal compiler-to-machine provenance needed for the first instruction
at native label 4.  A successful-compile provider should derive this from the
assembled code prefix; it is not inferred from patched runtime bytes. -/
def NativeLabel4GuardLoaded (image : Image) (machine : State) : Prop :=
  ∀ i byte, nativeLabel4GuardBytes[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.entry+13+i))) = byte

/-- A selected byte of the four-byte slice is the corresponding byte of the
published native-code list. -/
theorem stackGuardSlice_getElem? {code : List Byte}
    (guard : (code.drop 13).take 4 = nativeLabel4GuardBytes)
    {i : Nat} {byte : Byte}
    (selected : nativeLabel4GuardBytes[i]? = some byte) :
    code[13+i]? = some byte := by
  have bound : i < 4 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeLabel4GuardBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) guard
  simp only [List.getElem?_take, bound, ↓reduceIte,
    List.getElem?_drop, selected] at same
  exact same

/-- Successful full compilation plus the ordinary native-code loader fact
supplies the precise four bytes fetched at native label 4. -/
theorem fullCompile_nativeLabel4GuardLoaded {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine) :
    NativeLabel4GuardLoaded image machine := by
  have guard : (image.code.drop 13).take 4 = nativeLabel4GuardBytes := by
    simpa [nativeLabel4GuardBytes] using fullCompile_stackGuardBytes compiled
  have entry := (fullCompile_nativeEntry compiled).1
  intro i byte selected
  have codeByte := stackGuardSlice_getElem? guard selected
  simpa [entry, Nat.add_assoc] using loaded (13+i) byte codeByte

def nativeLabel4CmpInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.alu .cmp (.reg .sp)
    (.memory ⟨none, none, BitVec.ofNat 16 0xfffc, .ds⟩))))

theorem fetch_nativeLabel4_guard {image : Image} {machine : State}
    (loaded : NativeLabel4GuardLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+13)) :
    (fetch machine).take 4 = [0x3b,0x26,0xfc,0xff] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 4 = [0,1,2,3] := by decide
  rw [range]
  simp only [List.map_cons, List.map_nil]
  rw [cs, ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (image.entry+13) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (image.entry+13+i) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (image.entry+13) i
  rw [address 0, address 1, address 2, address 3]
  have b0 := loaded 0 (BitVec.ofNat 8 0x3b) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x26) (by rfl)
  have b2 := loaded 2 (BitVec.ofNat 8 0xfc) (by rfl)
  have b3 := loaded 3 (BitVec.ofNat 8 0xff) (by rfl)
  simp only [b0,b1,b2,b3,BitVec.toNat_ofNat]

/-- First reusable machine theorem for the full native evaluator: the actual
decoder consumes the certified four-byte stack guard at label 4. -/
theorem nativeLabel4_cmp_step {image : Image} {machine : State}
    (loaded : NativeLabel4GuardLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (image.entry+13)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel4CmpInstruction 4 machine) := by
  have fetched := fetch_nativeLabel4_guard loaded cs ip
  have decoded := nativeLabel4_cmp_decode ((fetch machine).drop 4)
  rw [← fetched, List.take_append_drop] at decoded
  exact ⟨.base nativeLabel4CmpInstruction,4,decoded,
    .base false nativeLabel4CmpInstruction 4 machine⟩

/-- `FullImageEvalEntry` supplies every control field needed by the first
native machine step; only the four-byte compiler provenance remains explicit. -/
theorem FullImageEvalEntry.nativeLabel4_cmp_step {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} (entry : FullImageEvalEntry image semantic machine limit reserve)
    (loaded : NativeLabel4GuardLoaded image machine) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel4CmpInstruction 4 machine) :=
  SlispCompiler.Correctness.nativeLabel4_cmp_step
    loaded entry.codeSegment entry.entry

/-- A successful compiler output discharges the remaining guard provenance
for any already-constructed full-image Eval entry. -/
theorem fullCompile_fullImageEvalEntry_label4_cmp_step {text : String}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageEvalEntry image semantic machine limit reserve) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeLabel4CmpInstruction 4 machine) :=
  entry.nativeLabel4_cmp_step
    (fullCompile_nativeLabel4GuardLoaded compiled entry.nativeCode)

/-- The actual BIOS-loaded image takes the native label-4 comparison step
immediately after its certified three-instruction entry sequence. -/
theorem fullCompile_nativeEntryAfterCall_label4_cmp_step {text : String}
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world)
    (loaded : before = loadBiosImage image) :
    ArchitectureCore.Step (nativeEntryAfterCall image before)
      (RuntimeCore.execute false nativeLabel4CmpInstruction 4
        (nativeEntryAfterCall image before)) := by
  exact fullCompile_fullImageEvalEntry_label4_cmp_step compiled
    (fullCompile_fullImageEvalEntry compiled resources initial loaded)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fetch_nativeLabel4_guard
#print axioms SlispCompiler.Correctness.nativeLabel4_cmp_step
#print axioms SlispCompiler.Correctness.FullImageEvalEntry.nativeLabel4_cmp_step
#print axioms SlispCompiler.Correctness.stackGuardSlice_getElem?
#print axioms SlispCompiler.Correctness.fullCompile_nativeLabel4GuardLoaded
#print axioms SlispCompiler.Correctness.fullCompile_fullImageEvalEntry_label4_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_label4_cmp_step
