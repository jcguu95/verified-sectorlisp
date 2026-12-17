import SlispCompiler.RawSource
import SectorLisp.X86.ArchitectureCore

namespace SlispCompiler
open SectorLisp SectorLisp.X86

/- Static expressions have native evaluation blocks. Dynamic code uses the
   original machine-code evaluator, whose recursive Eval entry is redirected
   back to native dispatch. DS retains the exact original bytes for Intern. -/
namespace Full

/-- Sector Lisp is case-sensitive and has no string/comment/quote shorthand
    syntax. Each printable byte at or below ')' is a one-byte token. -/
def tokenizeSource (text : String) : Result (List String) := do
  let mut tokens := []
  let mut word := ""
  for c in text.toList do
    if c.toNat > 127 then throw (.unsupported "source text accepts ASCII bytes")
    if c.toNat ≤ 41 then
      if !word.isEmpty then tokens := word::tokens; word := ""
      if c.toNat > 32 then tokens := String.singleton c::tokens
    else word := word.push c
  if !word.isEmpty then tokens := word::tokens
  return tokens.reverse

def internSource (name : String) : Front Nat := do
  let st ← get
  match st.records.find? (fun p => p.2 == name) with
  | some (offset,_) => return offset
  | none =>
    set {st with records := st.records ++ [(st.next,name)],next := st.next+name.toUTF8.size+1}
    return st.next

def datumSource : Nat → Sexp → Front Datum
  | 0, _ => throw (.capacity "source nesting exceeded")
  | _+1, .atom name => return .atom (← internSource name)
  | fuel+1, .list items => do
    let values ← items.mapM (datumSource fuel)
    return values.foldr Datum.cons (.atom 0)

def rawLabel (offset : Nat) : Nat := 100000+offset

def dispatchLabel (nodes : List Nat) : Nat :=
  match nodes[nodes.length/2]? with
  | some i => 50000+i
  | none => 5

def dispatchTree : Nat → List Nat → Result (List Asm)
  | 0, _ => .error (.invalid "dispatch construction exhausted")
  | _+1, [] => .ok []
  | fuel+1, nodes => do
    let middle := nodes.length/2
    let left := nodes.take middle
    let pivot::right := nodes.drop middle | throw (.invalid "missing dispatch pivot")
    let lhs ← dispatchTree fuel left
    let rhs ← dispatchTree fuel right
    return [.label (50000+pivot),cmpAx (32768+4*pivot),.branch .equal (1000+pivot),
      .branch .below (dispatchLabel left),.jump (dispatchLabel right)] ++ lhs ++ rhs

def stackGuard : List Asm :=
  [.bytes [0x3b,0x26,0xfc,0xff], .branch .below 3]

def checkFullDecoded : Nat → List Nat → Result Unit
  | 0, [] => .ok ()
  | 0, _::_ => .error (.invalid "full target decoder exhausted")
  | _+1, [] => .ok ()
  | fuel+1, bs@(_::_) => do
    let some (_,length) := ArchitectureCore.decode bs
      | throw (.invalid s!"full target decoder rejected {bs.take 6}")
    if length == 0 || length > bs.length then throw (.invalid "invalid full instruction length")
    checkFullDecoded fuel (bs.drop length)

/-- Check that a source image layout is compatible with the full runtime. -/
def validateFullLayout (layout : Layout) : Result Unit := do
  if layout.codeStart < 471 || layout.stackTop != 32768 || layout.heapStart != 32768 ||
      layout.symbolLimit > layout.stackBottom || layout.stackBottom ≥ layout.stackTop ||
      layout.heapLimit > 65532 || layout.heapLimit % 4 != 0 then
    throw (.invalid "incompatible full runtime memory layout")

/-- Check source writes against the data segment and pinned runtime prefix. -/
def validateFullSourceData : List (Nat × Byte) → Result Unit
  | [] => .ok ()
  | (offset,b)::rest =>
    if offset ≥ 65536 then
      .error (.invalid "data byte outside the data segment")
    else if offset < 471 && b.toNat != Binary.bytes.toArray[offset]! then
      .error (.invalid "source data changes the pinned runtime's atom view")
    else validateFullSourceData rest

/-- Check that every pointer in the prepared source image is represented. -/
def validateFullPointers (source : Image) : Result Unit := do
  let valid : Ptr → Bool := fun p => match p with
    | Ptr.atom s => decide (s < 32768)
    | .cell i => decide (i < source.initialHeap.size)
  if !(valid source.sourceRoot) || !(valid source.initialEnvironment) ||
      source.initialHeap.any (fun (p,q) => !(valid p) || !(valid q)) then
    throw (.invalid "source pointer is outside the initial represented heap")

def validateFullSegments (layout : Layout) (codeSegment : Nat) : Result Unit :=
  if layout.segment*16+65536 > codeSegment*16 ||
      codeSegment*16+65536 > 1048576 then
    .error (.invalid "physical code and data segments overlap or wrap")
  else .ok ()

def validateFullHeapCapacity (source : Image) (layout : Layout) : Result Unit :=
  if pointerWord (.cell source.initialHeap.size) ≥ layout.heapLimit-4 then
    .error (.capacity "initial full-language heap leaves no runtime space")
  else .ok ()

/-- Apply one assembled relative-jump patch without changing runtime size. -/
def patchRuntimeBytes (runtime : Array Nat) (base : Nat)
    (bytes : List Nat) : Array Nat :=
  bytes.zipIdx.foldl (fun runtime write =>
    runtime.setIfInBounds (base+write.2) write.1) runtime

/-- Resolve and apply runtime patches in source order. -/
def patchRuntime (labels : List (Nat × Nat)) :
    List (Nat × Nat × Nat) → Array Nat → Result (Array Nat)
  | [], runtime => .ok runtime
  | (offset,length,label)::patches, runtime => do
    let target ← lookupLabel labels label
    let bytes := [0xe9] ++ relativeBytes target (offset+3) ++
      List.replicate (length-3) 0x90
    patchRuntime labels patches (patchRuntimeBytes runtime offset bytes)

def buildRuntime (labels : List (Nat × Nat)) : Result (Array Nat) :=
  patchRuntime labels
    [(409,6,4),(240,6,6),(304,4,7),(288,3,8),(86,4,9),(170,4,10),(189,3,12)]
    (Binary.bytes.take 471 |>.toArray)

def buildRuntimeAndSymbolError (labels : List (Nat × Nat)) :
    Result (Array Nat × Nat) := do
  let runtime ← buildRuntime labels
  let symbolError ← lookupLabel labels 11
  return (runtime,symbolError)

def boundaryDataWrites (stackBottom heapLimit : Nat) : List (Nat × Byte) :=
  [(65532,stackBottom+32),(65534,heapLimit-4)].flatMap fun (offset,value) =>
    (wordBytes value).zipIdx.map fun (byte,index) =>
      (offset+index,BitVec.ofNat 8 byte)

/-- The fixed native entry block.  Keeping it separate makes the entry label,
    initial register setup and call into native Eval available to proofs without
    duplicating the compiler's byte-generation logic. -/
def nativeEntryAssembly (source : Image) : List Asm :=
  [.label 0,movImm .bx 2,movImm .ax (pointerWord source.sourceRoot),.call 4,
   .label 1,.bytes [0xc3],.label 2,.bytes [0xc3],.label 3,.bytes [0xc3],
   .label 11,.bytes [0xc3],.label 4]

/-- Exact bytes executed before entering native Eval.  Label 4 follows the
    four one-byte return stubs, hence the fixed near-call displacement 4. -/
def nativeEntryBytes (source : Image) : List Byte :=
  ([0xbb] ++ wordBytes 2 ++ [0xb8] ++ wordBytes (pointerWord source.sourceRoot) ++
    [0xe8,4,0]).map (BitVec.ofNat 8)

/-- Certify the executable entry prefix before publishing a full image. -/
def validateNativeEntry (source : Image) (code : List Byte) : Result Unit :=
  if code.take (nativeEntryBytes source).length = nativeEntryBytes source then
    .ok ()
  else .error (.invalid "native entry bytes disagree with the entry contract")

/-- Build the source-dependent body following `nativeEntryAssembly`. -/
def buildNativeAssemblyBody (source : Image) (layout : Layout) : Result (List Asm) := do
  let stack := stackGuard
  let mut asm : List Asm := stack
  -- Balanced dispatch preserves registers and avoids a linear scan per Eval.
  let nodes := List.range source.initialHeap.size
  asm := asm ++ [.jump (dispatchLabel nodes)] ++ (← dispatchTree (nodes.length+1) nodes)
  asm := asm ++ [.label 5,testReg .ax,.branch .equal (rawLabel 468),
    .branch .notSign (rawLabel 374),.jump (rawLabel 415)]
  for ((head,tail),i) in source.initialHeap.toList.zipIdx do
    let pointer := 32768+4*i
    let reject := 10000+i
    -- The header may change under an explicit external memory transition.
    -- Such a node must use the current-memory evaluator, not stale constants.
    asm := asm ++ [.label (1000+i),pushReg .si,movReg .si .ax,
      load .ax .si,cmpAx (pointerWord head),.branch .notEqual reject,
      load .ax .si 2,cmpAx (pointerWord tail),.branch .notEqual reject,
      movImm .ax pointer,popReg .si]
    if head == .atom 12 then
      asm := asm ++ [movImm .di (pointerWord tail),load .ax .di,.bytes [0xc3]]
    else if head == .atom 18 then
      asm := asm ++ [movImm .di (pointerWord tail),.jump (rawLabel 390)]
    else
      asm := asm ++ [pushReg .dx,pushReg .cx,pushReg .ax,
        movImm .di (pointerWord tail),.call (rawLabel 223),movReg .si .ax,
        popReg .ax,movImm .ax (pointerWord head),.call (rawLabel 334),.jump (rawLabel 448)]
    asm := asm ++ [.label reject,movImm .ax pointer,popReg .si,.jump 5]
  -- Cons and recursive runtime entries keep all argument and reader registers.
  asm := asm ++ [.label 6] ++ stack ++
    [.bytes [0x3b,0x0e,0xfe,0xff],.branch .above 2,
     .bytes [0x87,0xf9,0x89,0x0d,0x89,0x01],.jump (rawLabel 246),
     .label 7] ++ stack ++ [aluReg .cmp .di .dx,.branch .below (rawLabel 249),.jump (rawLabel 308),
     .label 8] ++ stack ++ [.call 9,.jump (rawLabel 291),
     .label 10] ++ stack ++ [testReg .si,.branch .sign (rawLabel 122),.jump (rawLabel 174)]
  -- Exact GetToken control flow, with a bound before every buffer byte write.
  asm := asm ++ [.label 9] ++ stack ++ [movReg .di .cx,.label 20,
    .bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21,
    .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0xaa,0x96],
    .label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],.call (rawLabel 149),
    .bytes [0x3c,0x20],.branch .belowOrEqual 20,
    .bytes [0x3c,0x29],.branch .belowOrEqual 22,
    .bytes [0x80,0xfa,0x29],.branch .above 20,.label 22,
    .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0x88,0x3d,0x96,0xc3]]
  -- Preserve the exact Intern scan and BP cache, but reject append operations
  -- that would overwrite the declared atom-name region or wrap a word.
  asm := asm ++ [.label 12] ++ stack ++ [pushReg .cx,movReg .bp .di,
    aluReg .sub .bp .cx,.bytes [0x45,0x31,0xff],.label 30,popReg .si,pushReg .si,
    movReg .cx .bp,movReg .ax .di,.bytes [0x38,0x3d],.branch .equal 32,
    .bytes [0xf3,0xa6],.branch .equal 33,.bytes [0x4f,0x31,0xc0],
    .label 31,.bytes [0xae],.branch .notEqual 31,.jump 30,
    .label 32,pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,
    .branch .below 11,cmpAx layout.symbolLimit,.branch .above 11,
    popReg .ax,.bytes [0xf3,0xa4],.label 33,popReg .cx,.bytes [0xc3]]
  return asm

/-- Complete native assembly, with a syntactically fixed entry prefix. -/
def buildNativeAssembly (source : Image) (layout : Layout) : Result (List Asm) := do
  return nativeEntryAssembly source ++ (← buildNativeAssemblyBody source layout)

/-- Compile a prepared source image; input pointers are data, never host code. -/
def compileImage (source : Image) : Result Image := do
  -- CS is disjoint from the data stack; use its whole remaining offset range.
  let layout := {source.layout with codeLimit := 65536}
  let codeSegment := 0x2000
  validateFullLayout layout
  validateFullPointers source
  validateFullSourceData source.dataBytes
  validateFullSegments layout codeSegment
  validateFullHeapCapacity source layout
  let asm ← buildNativeAssembly source layout
  let externals := [468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
    (fun offset => (rawLabel offset,offset))
  let (code,labels) ← assemble layout asm externals
  validateNativeEntry source code
  checkFullDecoded (code.length+1) (code.map BitVec.toNat)
  -- Full target decoder includes the explicit BIOS INT/IRET instructions.
  -- Label 0 is the first assembly item, so its offset is definitionally the
  -- beginning of the native code region.  Keep the lookup as a relocation
  -- sanity check, while exposing the entry contract directly in the image.
  let _entryLabel ← lookupLabel labels 0
  let entry := layout.codeStart
  let exit ← lookupLabel labels 1
  let heapError ← lookupLabel labels 2
  let stackError ← lookupLabel labels 3
  let data := (Binary.bytes.take 471).zipIdx.map (fun (b,i) => (i,BitVec.ofNat 8 b)) ++
    source.dataBytes ++ boundaryDataWrites layout.stackBottom layout.heapLimit
  let (runtime,symbolError) ← buildRuntimeAndSymbolError labels
  return {source with
    layout := layout
    codeSegment := codeSegment
    fullAssembly := true
    symbolError := some symbolError
    entry := entry
    exit := exit
    code := code
    labels := labels
    heapError := heapError
    stackError := stackError
    unboundError := stackError
    typeError := stackError
    unmatchedError := stackError
    runtimeCode := runtime.toList.zipIdx.map (fun (b,i) => (i,BitVec.ofNat 8 b))
    dataBytes := data }

/-- PROGRAM remains optional compiler metadata and is lowered to ordinary
    anonymous application and quoted lambda values. -/
def canonical (sexp : Sexp) : Result Sexp := do
  match sexp with
  | .list [.atom "PROGRAM",.list definitions,body] =>
    let defs ← definitions.mapM fun d => match d with
      | .list [.atom name,.list parameters,body] => pure (name,parameters,body)
      | _ => throw (.invalid "PROGRAM definition must be (NAME (PARAMETERS...) BODY)")
    let lambda := Sexp.list [.atom "LAMBDA",.list (defs.map (fun d => .atom d.1)),body]
    let args := defs.map fun (_,parameters,body) =>
      Sexp.list [.atom "QUOTE",.list [.atom "LAMBDA",.list parameters,body]]
    return .list (lambda::args)
  | _ => return sexp

def initialSymbols : SymbolTable :=
  {records := builtinSymbols.filter (fun p => p.1 < 471) ++ [(471,"LAMBDA")],next := 478}

/-- Data-segment writes for a materialized source heap, in cell and byte order. -/
def heapDataBytes (base : Nat) (heap : Array Cell) : List (Nat × Byte) :=
  (heap.toList.zipIdx.map fun (cell,i) =>
    (wordBytes (pointerWord cell.1) ++ wordBytes (pointerWord cell.2)).zipIdx.map
      (fun (b,j) => (base+4*i+j,BitVec.ofNat 8 b))).flatten

def prepareCompiledSource (program : Program) (root : Ptr)
    (heap : Array Cell) : Result Image := do
  let source ← SlispCompiler.compile program
  let data ← symbolBytes program source.layout
  return {source with
    initialHeap := heap
    sourceRoot := root
    dataBytes := data ++ heapDataBytes 32768 heap}

/-- The caller may carry atom names between evaluations; each image gets a
    fresh source heap and empty dynamic environment. -/
def prepareWithSymbols (text : String) (initial : SymbolTable) : Result Image := do
  let tokens ← tokenizeSource text
  let (sexp,rest) ← parseOne (tokens.length+1) tokens
  if !rest.isEmpty then throw (.invalid "expected a single source expression")
  let sexp ← canonical sexp
  let (datum,table) ← (datumSource 2048 sexp).run initial
  let (root,build) ← (materializeDatum datum).run {}
  let program : Program := {functions := [],body := .nil,symbols := table.records}
  prepareCompiledSource program root build.heap

def compileWithSymbols (text : String) (initial : SymbolTable) : Result Image := do
  let source ← prepareWithSymbols text initial
  compileImage source

def compile (text : String) : Result Image := compileWithSymbols text initialSymbols

end Full
end SlispCompiler
