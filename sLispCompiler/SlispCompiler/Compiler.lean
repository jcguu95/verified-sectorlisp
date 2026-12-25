import SlispCompiler.Assembler

namespace SlispCompiler
open SectorLisp SectorLisp.X86

set_option maxRecDepth 8192

structure BuildState where
  heap : Array Cell := #[]
  literals : List (Datum × Ptr) := []
  code : Array Asm := #[]
  fresh : Nat := 1000

abbrev Build := StateT BuildState Result

def emit (items : List Asm) : Build Unit := do
  let mut guarded : Array Asm := #[]
  for item in items do
    let pushes := match item with
      | .call _ => true
      | .bytes [b] => 0x50 ≤ b && b ≤ 0x57
      | _ => false
    if pushes then guarded := guarded ++ #[aluReg .cmp .sp .bx, .branch .below 10]
    guarded := guarded.push item
  modify fun s => {s with code := s.code ++ guarded}
def freshLabel : Build Nat := do
  let s ← get
  set {s with fresh := s.fresh+1}
  return s.fresh
def cell (p q : Ptr) : Build Ptr := do
  let s ← get
  set {s with heap := s.heap.push (p,q)}
  return .cell s.heap.size

def makeList : List Ptr → Build Ptr
  | [] => pure (.atom 0)
  | p::ps => do let q ← makeList ps; cell p q

def materializeDatum : Datum → Build Ptr
  | .atom s => pure (.atom s)
  | .cons p q => do
    let p ← materializeDatum p
    let q ← materializeDatum q
    cell p q

def literal (datum : Datum) : Build Ptr := do
  let p ← materializeDatum datum
  modify fun s => {s with literals := s.literals ++ [(datum,p)]}
  return p

/- The AST-to-source-heap adapter records each literal occurrence separately.
   Code generation consumes those pointers in the same traversal order. Equal
   quoted lists must not be pooled: EQ can distinguish their identities. -/
def materializeExpr : Nat → Expr → Build Ptr
  | 0, _ => throw (.capacity "source AST depth exceeds compiler fuel")
  | fuel+1, expr => do
    match expr with
    | .nil => return .atom 0
    | .variable s => return .atom s
    | .quote d => makeList [.atom 12, ← literal d]
    | .primitive op args =>
      let values ← args.mapM (materializeExpr fuel)
      makeList (.atom op.tag :: values)
    | .call name args =>
      let values ← args.mapM (materializeExpr fuel)
      makeList (.atom name :: values)
    | .conditional clauses =>
      let values ← clauses.mapM fun (test,body) => do
        makeList [← materializeExpr fuel test, ← materializeExpr fuel body]
      makeList (.atom 18 :: values)

def validateDatum : Nat → Datum → Result Unit
  | 0, _ => .error (.capacity "quoted datum too deep")
  | _+1, .atom s => if s < 32768 then .ok () else .error (.invalid "atom offset is not a valid atom")
  | fuel+1, .cons p q => do validateDatum fuel p; validateDatum fuel q

def validateExpr (program : Program) : Nat → Expr → Result Unit
  | 0, _ => .error (.capacity "AST exceeds compiler fuel")
  | fuel+1, expr => do
    match expr with
    | .nil => pure ()
    | .variable s =>
      if s == 0 || s >= 32768 then throw (.invalid "invalid variable offset")
      if program.functions.any (fun f => f.name == s) then
        throw (.unsupported "function values cannot escape as variables")
    | .quote d => validateDatum fuel d
    | .primitive op args =>
      if args.length != op.arity then throw (.invalid "primitive arity mismatch")
      for arg in args do validateExpr program fuel arg
    | .conditional clauses =>
      if clauses.isEmpty then throw (.invalid "COND needs at least one clause")
      for (test,body) in clauses do
        validateExpr program fuel test
        validateExpr program fuel body
    | .call name args =>
      let some fn := program.functions.find? (fun f => f.name == name)
        | throw (.invalid s!"undefined static function {name}")
      if fn.parameters.length != args.length then throw (.invalid "function arity mismatch")
      for arg in args do validateExpr program fuel arg

def validateProgram (program : Program) (layout : Layout) : Result Unit := do
  if layout.heapStart != 32768 || layout.segment != 0x7c0 then
    throw (.unsupported "the inherited pointer model requires heapStart=0x8000 and segment=0x7c0")
  if !(512 ≤ layout.codeStart && layout.symbolLimit ≤ layout.codeStart &&
      layout.codeStart < layout.codeLimit && layout.codeLimit ≤ layout.stackBottom &&
      layout.stackBottom < layout.stackTop && layout.stackTop ≤ layout.heapStart &&
      layout.heapStart < layout.heapLimit && layout.heapLimit ≤ 65532 && layout.heapLimit % 4 == 0) then
    throw (.invalid "overlapping, wrapping or misaligned memory layout")
  let mut seen := []
  for fn in program.functions do
    if fn.name ≤ 50 || fn.name ≥ 32768 || seen.contains fn.name then
      throw (.invalid "invalid or duplicate function symbol")
    seen := fn.name::seen
    let mut params := []
    for p in fn.parameters do
      if p == 0 || p >= 32768 || params.contains p then throw (.invalid "invalid or duplicate parameter")
      if program.functions.any (fun f => f.name == p) then
        throw (.unsupported "a parameter may not shadow a statically selected function")
      params := p::params
    validateExpr program 2048 fn.body
  validateExpr program 2048 program.body

def functionLabel (program : Program) (name : Nat) : Result Nat :=
  match program.functions.findIdx? (fun fn => fn.name == name) with
  | some i => .ok (100+i)
  | none => .error (.invalid "unknown function")

/- Runtime labels: 0 entry, 1 successful stop, 2 heap error, 3 unbound,
   4 type error, 5 unmatched COND, 6 Cons, 7 Gc, 8 old-pointer return, 9 Assoc. -/
def collectResult : List Asm :=
  [popReg .dx, movReg .si .cx, movReg .di .ax, .call 7,
   movReg .di .dx, aluReg .sub .cx .si, .bytes [0xf3,0xa4],
   movReg .cx .di, popReg .dx]

def applyPrimitive (op : Primitive) : Build Unit := do
  emit [movReg .si .ax, load .di .si]
  match op with
  | .car | .cdr =>
    emit [testReg .di, .branch .notSign 4,
      load .ax .di (if op == .cdr then 2 else 0)]
  | .cons => emit [load .si .si 2, load .ax .si, .call 6]
  | .eq =>
    let yes ← freshLabel
    let done ← freshLabel
    emit [load .si .si 2, load .ax .si, aluReg .cmp .di .ax,
      .branch .equal yes, movImm .ax 0, .jump done,
      .label yes, movImm .ax 4, .label done]
  | .atom =>
    let yes ← freshLabel
    let done ← freshLabel
    emit [testReg .di, .branch .notSign yes, movImm .ax 0, .jump done,
      .label yes, movImm .ax 4, .label done]

mutual
  def compileExpr (program : Program) : Nat → Expr → Build Unit
    | 0, _ => throw (.capacity "code generation fuel exhausted")
    | fuel+1, expr => do
      match expr with
      | .nil => emit [movImm .ax 0]
      | .variable name => emit [movImm .ax name, .call 9]
      | .quote datum =>
        let s ← get
        let (prepared,p)::rest := s.literals
          | throw (.invalid "missing prepared literal")
        if prepared != datum then throw (.invalid "literal traversal order mismatch")
        set {s with literals := rest}
        emit [movImm .ax (pointerWord p)]
      | .conditional clauses =>
        let done ← freshLabel
        compileClauses program fuel clauses done
        emit [.label done]
      | .primitive op args =>
        emit [pushReg .dx, pushReg .cx]
        compileArguments program fuel args
        applyPrimitive op
        emit collectResult
      | .call name args =>
        let some fn := program.functions.find? (fun f => f.name == name)
          | throw (.invalid "missing static function")
        let label ← functionLabel program name
        emit [pushReg .dx, pushReg .cx]
        compileArguments program fuel args
        emit [movReg .si .ax]
        for parameter in fn.parameters do
          emit [load .ax .si, movImm .di parameter, .call 6,
            movReg .di .ax, movReg .ax .dx, .call 6, movReg .dx .ax, load .si .si 2]
        emit [.call label]
        emit collectResult

  /-- Evaluate left to right, allocate the value list right to left, matching
      Evlis. Child collections cannot invalidate previously saved values. -/
  def compileArguments (program : Program) : Nat → List Expr → Build Unit
    | 0, _ => throw (.capacity "argument compilation fuel exhausted")
    | _+1, [] => emit [movImm .ax 0]
    | fuel+1, arg::args => do
      compileExpr program fuel arg
      emit [pushReg .ax]
      compileArguments program fuel args
      emit [popReg .di, .call 6]

  def compileClauses (program : Program) : Nat → List (Expr × Expr) → Nat → Build Unit
    | 0, _, _ => throw (.capacity "COND compilation fuel exhausted")
    | _+1, [], _ => emit [.jump 5]
    | fuel+1, (test,body)::rest, done => do
      let skip ← freshLabel
      compileExpr program fuel test
      emit [testReg .ax, .branch .equal skip]
      compileExpr program fuel body
      emit [.jump done, .label skip]
      compileClauses program fuel rest done
end

def compileRuntime (layout : Layout) : Build Unit := do
  let allocOK ← freshLabel
  let lookupLoop ← freshLabel
  let lookupNext ← freshLabel
  emit [ .label 6, movImm .bp (layout.heapLimit-4), aluReg .cmp .cx .bp,
    .branch .belowOrEqual allocOK, .jump 2, .label allocOK,
    .bytes [0x87,0xf9], store .di .cx, store .di .ax 2,
    lea .cx .di 4, movReg .ax .di, .bytes [0xc3],
    .label 7, aluReg .cmp .di .dx, .branch .below 8,
    load .bp .di 2, pushReg .bp, load .di .di, .call 7,
    popReg .di, pushReg .ax, .call 7, popReg .di, .call 6,
    aluReg .sub .ax .si, aluReg .add .ax .dx, .bytes [0xc3],
    .label 8, movReg .ax .di, .bytes [0xc3],
    .label 9, movReg .si .dx, .label lookupLoop,
    testReg .si, .branch .equal 3, load .di .si, load .bp .di,
    aluReg .cmp .bp .ax, .branch .notEqual lookupNext,
    load .ax .di 2, .bytes [0xc3], .label lookupNext,
    load .si .si 2, .jump lookupLoop]

abbrev SymbolBytesAcc := List (Nat × Byte) × List Nat × Nat

/-- Explicit recursive form of one symbol-record byte loop. -/
def writeSymbolBytes : List UInt8 → SymbolBytesAcc → Result SymbolBytesAcc
  | [], acc => .ok acc
  | byte::bytes, (written,offsets,index) =>
      if offsets.contains index then
        .error (.invalid "overlapping symbol records")
      else
        writeSymbolBytes bytes
          ((index,byte.toBitVec)::written,index::offsets,index+1)

/-- Explicit recursive form of symbol-record emission. -/
def writeSymbolRecords (layout : Layout) :
    List (Nat × String) → (List (Nat × Byte) × List Nat) →
      Result (List (Nat × Byte) × List Nat)
  | [], acc => .ok acc
  | (offset,name)::records, (written,offsets) =>
      let bytes := name.toUTF8.toList
      if name.isEmpty || bytes.any (fun b => b == 0 || b > 127) then
        .error (.invalid "symbols must be nonempty ASCII names without NUL")
      else if offset+bytes.length+1 > layout.symbolLimit then
        .error (.capacity "symbol table overlaps code")
      else do
        let (written,offsets,_) ←
          writeSymbolBytes (bytes ++ [0]) (written,offsets,offset)
        writeSymbolRecords layout records (written,offsets)

def symbolBytes (program : Program) (layout : Layout) : Result (List (Nat × Byte)) := do
  let (written,_) ← writeSymbolRecords layout program.symbols ([],[])
  return written.reverse

def compile (program : Program) (layout : Layout := {}) : Result Image := do
  validateProgram program layout
  let names ← symbolBytes program layout
  let build : Build (Ptr × Ptr) := do
    let sourceRoot ← materializeExpr 2048 program.body
    let mut env := Ptr.atom 0
    for fn in program.functions do
      let body ← materializeExpr 2048 fn.body
      let params ← makeList (fn.parameters.map Ptr.atom)
      let value ← makeList [.atom 512,params,body]
      let pair ← cell (.atom fn.name) value
      env ← cell pair env
    emit [.label 0, movImm .bx (layout.stackBottom+2)]
    compileExpr program 2048 program.body
    emit [.jump 1]
    for (fn,i) in program.functions.zipIdx do
      emit [.label (100+i)]
      compileExpr program 2048 fn.body
      emit [.bytes [0xc3]]
    compileRuntime layout
    for label in [1,2,3,4,5,10] do emit [.label label, .jump label]
    return (sourceRoot,env)
  let ((sourceRoot,env),built) ← build.run {}
  if !built.literals.isEmpty then throw (.invalid "unconsumed prepared literals")
  if layout.heapStart+4*built.heap.size >= layout.heapLimit then
    throw (.capacity "static source and literal heap fills the heap region")
  let (code,labels) ← assemble layout built.code.toList
  let _ ← checkDecoded (code.length+1) (code.map BitVec.toNat)
  let mut data := names
  for ((p,q),i) in built.heap.toList.zipIdx do
    for (b,j) in (wordBytes (pointerWord p) ++ wordBytes (pointerWord q)).zipIdx do
      data := data ++ [(layout.heapStart+4*i+j,BitVec.ofNat 8 b)]
  return {
    layout := layout
    entry := (← lookupLabel labels 0)
    exit := (← lookupLabel labels 1)
    heapError := (← lookupLabel labels 2)
    unboundError := (← lookupLabel labels 3)
    typeError := (← lookupLabel labels 4)
    unmatchedError := (← lookupLabel labels 5)
    stackError := (← lookupLabel labels 10)
    code := code
    dataBytes := data
    initialHeap := built.heap
    initialEnvironment := env
    sourceRoot := sourceRoot
    labels := labels
    symbols := program.symbols }

end SlispCompiler
