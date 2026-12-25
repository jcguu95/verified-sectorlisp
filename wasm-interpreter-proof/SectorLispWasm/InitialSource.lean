import SectorLispWasm.InitialBuiltins
import SectorLispWasm.ReadEvalMemory

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000

namespace SectorLisp.WasmBridge.InitialSource
open Wasm SlispCompiler.Wasm

/-- Original runtime source bytes with the actual appended LAMBDA spelling.
This source image is independent of the allocated Wasm memory. -/
def bytes : List X86.Byte :=
  (X86.Binary.bytes.take 471).map (BitVec.ofNat 8) ++ [76,65,77,66,68,65,0]

theorem bytes_length : bytes.length = 478 := by decide_cbv

theorem data_bytes : InitialData.first.init = bytes := by
  rw [← List.take_append_drop 471 InitialData.first.init,
    InitialBuiltins.original_prefix, InitialBuiltins.lambda_suffix]
  rfl

def byte (a : Nat) : X86.Byte := bytes[a]?.getD 0

def half (a : Nat) : I32 := BitVec.ofNat 32 ((byte a).toNat + 256*(byte (a+1)).toNat)

/-- At an empty heap, a represented initial field must be an atom: no cell is
allocated. This is the maximal partial domain below the initial name frontier
whose two original halfword reads are both representable in that empty heap.
It neither assigns fields to newly interned names nor assumes future execution. -/
def atomicFields (symbol : Nat) : Option Cell :=
  if symbol+3 < bytes.length then
    if (half symbol).toNat < 32768 ∧ (half (symbol+2)).toNat < 32768 then
      some (.atom (half symbol).toNat, .atom (half (symbol+2)).toNat)
    else none
  else none

/-- Exact initial source-domain characterization, for EVERY offset and field pair. -/
theorem atomic_fields_iff (symbol : Nat) (p q : Ptr) :
    atomicFields symbol = some (p,q) ↔
      symbol+3 < 478 ∧ (half symbol).toNat < 32768 ∧
      (half (symbol+2)).toNat < 32768 ∧
      p = .atom (half symbol).toNat ∧ q = .atom (half (symbol+2)).toNat := by
  unfold atomicFields
  rw [bytes_length]
  by_cases room : symbol+3 < 478
  · by_cases head : (half symbol).toNat < 32768
    · by_cases tail : (half (symbol+2)).toNat < 32768
      · simp [room,head,tail,eq_comm]
      · simp [room,head,tail]
    · simp [room,head]
  · simp [room]

/-- Every source-image byte below the initial frontier is physically present. -/
theorem byte_stored (a : Nat) (bound : a < 478) :
    memoryView InitialData.memory.data a = byte a := by
  rw [InitialData.byte_view]
  simp only [bound,ite_true,data_bytes,byte]

/-- The actual two-byte load agrees with the independent original source image. -/
theorem half_stored (a : Nat) (bound : a+1 < 478) :
    halfAt InitialData.memory a = half a := by
  unfold halfAt half
  rw [byte_stored a (by omega), byte_stored (a+1) bound]
  rfl

/-- Completeness of this initial domain for every protected offset and pair
represented in the original EMPTY heap. This rules out selecting just convenient
builtin cases: every such actual physical read belongs to atomicFields. -/
theorem atomic_fields_complete (symbol : Nat) (p q : Ptr)
    (room : symbol+3 < 478) (hp : X86.PtrInHeap 0 p) (hq : X86.PtrInHeap 0 q)
    (head : halfAt InitialData.memory symbol = runtimeWord p)
    (tail : halfAt InitialData.memory (symbol+2) = runtimeWord q) :
    atomicFields symbol = some (p,q) := by
  rw [half_stored symbol (by omega)] at head
  rw [half_stored (symbol+2) (by omega)] at tail
  cases p with
  | cell index => change index < 0 at hp; omega
  | atom car =>
    cases q with
    | cell index => change index < 0 at hq; omega
    | atom cdr =>
      change car < 32768 at hp
      change cdr < 32768 at hq
      have carEq : (half symbol).toNat = car := by
        simpa only [runtimeWord_toNat (p := .atom car) hp,SlispCompiler.pointerWord] using congrArg BitVec.toNat head
      have cdrEq : (half (symbol+2)).toNat = cdr := by
        simpa only [runtimeWord_toNat (p := .atom cdr) hq,SlispCompiler.pointerWord] using congrArg BitVec.toNat tail
      apply (atomic_fields_iff symbol (.atom car) (.atom cdr)).mpr
      exact ⟨room,by omega,by omega,by rw [carEq],by rw [cdrEq]⟩

def state (world : X86.BiosWorld) : AssemblyLisp.EvalState :=
  { data := ⟨fun _ => none,0⟩, atomicFields := atomicFields, cache := 0, world := world }

def reader (world : X86.BiosWorld) : AssemblyReader.ReaderState :=
  ⟨state world,InitialBuiltins.originalRecords,478,0⟩

/-- Full initial evaluator memory: empty original heap and ALL defined initial
atomic fields have actual physical loads and encoded pointers. -/
theorem eval_memory (world : X86.BiosWorld) : EvalMemory (state world) InitialData.memory := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨heapStored_empty _ _,?_,?_,?_,?_,?_⟩
    · intro index p q found; cases found
    · intro index bound; change index < 0 at bound; omega
    · intro index bound; change index < 0 at bound; omega
    · intro index bound; change index < 0 at bound; omega
    · intro index p q found; cases found
  · rw [InitialData.memory_length]; exact Nat.le_refl _
  · intro symbol p q found
    obtain ⟨room,head,tail,rfl,rfl⟩ := (atomic_fields_iff symbol p q).mp found
    refine ⟨by omega,head,tail,?_,?_⟩
    · rw [half_stored symbol (by omega)]
      simp only [runtimeWord,SlispCompiler.pointerWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    · rw [half_stored (symbol+2) (by omega)]
      simp only [runtimeWord,SlispCompiler.pointerWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Initial atomic fields are protected by the existing READ byte-frame theorem. -/
theorem reader_atomic_below (world : X86.BiosWorld) : ReaderAtomicBelow (reader world) := by
  intro symbol p q found
  exact ((atomic_fields_iff symbol p q).mp found).1

/-- Every actual builtin offset, including LAMBDA, lies in this initial typed
atomic domain; the finite certificate checks original bytes, not guessed fields. -/
theorem builtin_domain : ∀ j : Fin 12,
    let offset := InitialBuiltins.records[j.val]'(by rw [InitialBuiltins.count]; exact j.isLt) |>.1
    atomicFields offset = some (.atom (half offset).toNat,.atom (half (offset+2)).toNat) := by
  decide_cbv

/-- Actual initialized READ state and memory, independent original source
atomic memory, and its READ preservation domain hold together. Initial-name
search compatibility and every-node metadata remain separate obligations. -/
theorem initial_representation (world : X86.BiosWorld) :
    ReadRuntimeState (InitialRuntime.runtime InitialBuiltins.records InitialBuiltins.count).toReadRuntime
      0 1000000 478 0 0 0 0 InitializedStore.store InitialData.memory ∧
    ReadMemory (InitialRuntime.runtime InitialBuiltins.records InitialBuiltins.count).toReadRuntime
      (state world).data.heap (state world).data.next 478 [] InitialData.memory ∧
    EvalMemory (state world) InitialData.memory ∧ ReaderAtomicBelow (reader world) := by
  obtain ⟨machine,memory⟩ := InitialBuiltins.initial_reader
  exact ⟨machine,memory,eval_memory world,reader_atomic_below world⟩

end SectorLisp.WasmBridge.InitialSource

#print axioms SectorLisp.WasmBridge.InitialSource.bytes_length
#print axioms SectorLisp.WasmBridge.InitialSource.data_bytes
#print axioms SectorLisp.WasmBridge.InitialSource.atomic_fields_iff
#print axioms SectorLisp.WasmBridge.InitialSource.byte_stored
#print axioms SectorLisp.WasmBridge.InitialSource.half_stored
#print axioms SectorLisp.WasmBridge.InitialSource.atomic_fields_complete
#print axioms SectorLisp.WasmBridge.InitialSource.eval_memory
#print axioms SectorLisp.WasmBridge.InitialSource.reader_atomic_below
#print axioms SectorLisp.WasmBridge.InitialSource.builtin_domain
#print axioms SectorLisp.WasmBridge.InitialSource.initial_representation
