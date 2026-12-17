import SlispCompiler.FullCompiler
import SlispCompiler.BiosHarness
import SectorLisp.AssemblyConcreteEval
import SectorLisp.X86.BiosExecution
import SectorLisp.X86.RuntimeEvalRep

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86
open SectorLisp.AssemblyConcrete

/-!
The common contract between the source compiler, emitted bytes, the 8086 event
semantics and the loader/BIOS boundary.  These definitions deliberately do not
assert that compilation or execution succeeds.  `ProofBundle` is inhabited
only after each independently reviewable layer has been proved.
-/

/-- The compiler array viewed as the heap function used by Lisp semantics. -/
def imageHeap (image : Image) : Heap := fun address => image.initialHeap[address]?

/-- Exact native-code bytes at the compiler-selected code segment. -/
def CodeBytesLoaded (image : Image) (st : State) : Prop :=
  ∀ i byte, image.code[i]? = some byte →
    st.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.layout.codeStart+i))) = byte

/-- The fixed native entry prefix, addressed at the compiler-selected entry. -/
def NativeEntryBytesLoaded (image : Image) (st : State) : Prop :=
  ∀ i byte, (Full.nativeEntryBytes image)[i]? = some byte →
    st.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.entry+i))) = byte

/-- Exact patched runtime bytes at their declared offsets. -/
def RuntimePatchesLoaded (image : Image) (st : State) : Prop :=
  ∀ offset byte, (offset,byte) ∈ image.runtimeCode →
    st.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 offset)) = byte

/-- One explicit post-patch byte view and its image/memory evidence. -/
def PatchedRuntimeView (image : Image) (st : State)
    (byte : Nat → Byte) : Prop :=
  (∀ offset, offset < 471 → (offset,byte offset) ∈ image.runtimeCode) ∧
  ∀ offset, offset < 471 →
    st.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 offset)) = byte offset

/-- Total loaded-code view of the compiler-patched 471-byte runtime.  Unlike
    `RuntimeCodeLoaded`, the witness records the actual post-patch byte at each
    offset and therefore does not assert equality with the original binary. -/
def PatchedRuntimeCodeLoaded (image : Image) (st : State) : Prop :=
  ∃ byte : Nat → Byte, PatchedRuntimeView image st byte

/-- Bytes supplied in the data image, including the source heap and names. -/
def DataBytesLoaded (image : Image) (st : State) : Prop :=
  ∀ offset byte, (offset,byte) ∈ image.dataBytes →
    st.memory (physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 offset)) = byte

/-- The exact compiler image and the semantic input agree before execution.
The loader equation is retained, so later proofs cannot replace it by a
convenient hand-written initial state. -/
structure InitialImageRep (image : Image) (semantic : RuntimeEvalState)
    (machine : State) (world : BiosWorld) : Prop where
  loaded : machine = loadBiosImage image
  heap : semantic.eval.data.heap = imageHeap image
  frontier : semantic.eval.data.next = image.initialHeap.size
  externalWorld : semantic.eval.world = world
  represented : RuntimeEvalRep semantic machine
  rootBound : PtrInHeap image.initialHeap.size image.sourceRoot
  environmentBound : PtrInHeap image.initialHeap.size image.initialEnvironment
  capacity : image.initialHeap.size < 8192

/-- Successful machine exit, including the result identity, observable world,
restored stack, live semantic representation and preservation of both native
and patched code. -/
structure ExitPost (image : Image) (semantic : RuntimeEvalState) (result : Ptr)
    (machine : State) (world : BiosWorld) : Prop where
  segment : machine.segments .cs = BitVec.ofNat 16 image.executionSegment
  instructionPointer : machine.ip = BitVec.ofNat 16 image.exit
  resultWord : machine.regs .ax = encodePtr result
  stack : machine.regs .sp = BitVec.ofNat 16 image.layout.stackTop
  externalWorld : semantic.eval.world = world
  represented : RuntimeEvalRep semantic machine
  code : CodeBytesLoaded image machine
  runtime : RuntimePatchesLoaded image machine

/-- A complete relational execution of the actual decoder/executor and the
explicit BIOS service model.  Events are not reconstructed from output text. -/
def MachineReachesExit (image : Image) (before : State) (initialWorld : BiosWorld)
    (semantic : RuntimeEvalState) (result : Ptr) (events : List BiosEvent) : Prop :=
  ∃ count after finalWorld,
    SectorLisp.X86.BiosExecution count before after initialWorld finalWorld events ∧
    ExitPost image semantic result after finalWorld

/-- Explicit whole-run resource and environment assumptions.  The semantic
derivation supplies source termination and exact READ/PRINT events, but no
machine endpoint.  Bounds are independently checked by the future lowering
proof and therefore are not hidden inside a successful execution premise. -/
structure RunResources (image : Image)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (input : RuntimeEvalState) where
  output : RuntimeEvalState
  result : Ptr
  events : List BiosEvent
  semantic : AssemblyConcrete.Eval reader printer input image.sourceRoot
    image.initialEnvironment output result events
  instructionBound : Nat
  stackBytes : Nat
  heapCells : Nat
  stackFits : stackBytes ≤ image.layout.stackTop-image.layout.stackBottom
  heapFits : image.initialHeap.size+heapCells <
    (image.layout.heapLimit-image.layout.heapStart)/4

/-- Decoder coverage produced by the runtime decoder, consuming every byte. -/
inductive RuntimeDecodeStream : List Nat → Prop where
  | nil : RuntimeDecodeStream []
  | cons {bytes : List Nat} {instruction : RuntimeCore.Instruction} {length : Nat} :
      RuntimeCore.decode bytes = some (instruction,length) →
      0 < length → length ≤ bytes.length →
      RuntimeDecodeStream (bytes.drop length) → RuntimeDecodeStream bytes

/-- Decoder coverage for full images, including INT and IRET. -/
inductive ArchitectureDecodeStream : List Nat → Prop where
  | nil : ArchitectureDecodeStream []
  | cons {bytes : List Nat} {instruction : ArchitectureCore.Instruction} {length : Nat} :
      ArchitectureCore.decode bytes = some (instruction,length) →
      0 < length → length ≤ bytes.length →
      ArchitectureDecodeStream (bytes.drop length) → ArchitectureDecodeStream bytes

/-- The assembler checker is sound for every accepted byte stream. -/
def AssemblerDecoderCorrect : Prop :=
  ∀ {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {count : Nat},
    assemble layout items external = .ok (bytes,labels) →
    checkDecoded (bytes.length+1) (bytes.map BitVec.toNat) = .ok count →
    RuntimeDecodeStream (bytes.map BitVec.toNat)

/-- The full-image checker is sound for every accepted native stream. -/
def FullDecoderCorrect : Prop :=
  ∀ {bytes : List Byte},
    Full.checkFullDecoded (bytes.length+1) (bytes.map BitVec.toNat) = .ok () →
    ArchitectureDecodeStream (bytes.map BitVec.toNat)

/-- All successful assembler label tables arise from the declared labels and
externals; this is the first relocation invariant used by code generation. -/
def AssemblerLabelsCorrect : Prop :=
  ∀ {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte},
    assemble layout items external = .ok (bytes,labels) →
    ∃ own, labelPositions layout.codeStart items = .ok own ∧ labels = own++external

/-- Loader obligations are exact byte/register facts, not an emulator test. -/
def LoaderCorrect : Prop :=
  ∀ text image, Full.compile text = .ok image →
    let st := loadBiosImage image
    st.ip = BitVec.ofNat 16 image.entry ∧
    st.segments .cs = BitVec.ofNat 16 image.executionSegment ∧
    st.segments .ds = BitVec.ofNat 16 image.layout.segment ∧
    st.regs .sp = BitVec.ofNat 16 image.layout.stackTop ∧
    st.regs .cx = encodePtr (.cell image.initialHeap.size) ∧
    st.regs .dx = encodePtr image.initialEnvironment ∧
    CodeBytesLoaded image st ∧ RuntimePatchesLoaded image st ∧ DataBytesLoaded image st

/-- The compiler's natural-number pointer encoding and the machine model's
16-bit encoding are definitionally the same word. -/
theorem pointerWord_encoded (pointer : Ptr) :
    BitVec.ofNat 16 (pointerWord pointer) = encodePtr pointer := by
  cases pointer <;> rfl

/-- The already-defined event execution relation has both required meanings:
it erases to actual architectural steps and updates the external world by the
same ordered events. -/
structure EventExecutionCorrect : Prop where
  erases : ∀ {count : Nat} {before after : State} {world finalWorld : BiosWorld}
    {events : List BiosEvent},
    SectorLisp.X86.BiosExecution count before after world finalWorld events →
    ArchitectureCore.Steps count before after
  observes : ∀ {count : Nat} {before after : State} {world finalWorld : BiosWorld}
    {events : List BiosEvent},
    SectorLisp.X86.BiosExecution count before after world finalWorld events →
    observeBiosEvents world events = some finalWorld

/-- Compiler semantic preservation for every finite concrete source run. -/
def CompilerCorrect : Prop :=
  ∀ {text : String} {image : Image}, Full.compile text = .ok image →
  ∀ {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input : RuntimeEvalState} {world : BiosWorld} {before : State},
    InitialImageRep image input before world →
    ∀ resources : RunResources image reader printer input,
      MachineReachesExit image before world resources.output resources.result resources.events

/-- Final theorem shape: compilation produces an image, source semantics and
the actual machine agree on result identity and events, and an execution to the
declared exit exists under the stated finite resources. -/
def EndToEndCorrect : Prop :=
  ∀ {text : String} {image : Image}, Full.compile text = .ok image →
  ∀ {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input : RuntimeEvalState} {world : BiosWorld} {before : State},
    InitialImageRep image input before world →
    ∀ resources : RunResources image reader printer input,
      ∃ count after finalWorld,
        count ≤ resources.instructionBound ∧
        SectorLisp.X86.BiosExecution count before after world finalWorld resources.events ∧
        ExitPost image resources.output resources.result after finalWorld

/-- Reviewable decomposition of the requested end-to-end result. -/
structure ProofBundle : Prop where
  assemblerDecoder : AssemblerDecoderCorrect
  fullDecoder : FullDecoderCorrect
  assemblerLabels : AssemblerLabelsCorrect
  loader : LoaderCorrect
  events : EventExecutionCorrect
  compiler : CompilerCorrect
  endToEnd : EndToEndCorrect

/-- The event layer of the common contract is already discharged by the
existing generic BIOS execution theorems. -/
theorem eventExecutionCorrect : EventExecutionCorrect where
  erases run := bios_execution_steps run
  observes run := bios_execution_observed run

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.eventExecutionCorrect
