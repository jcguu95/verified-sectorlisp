import SlispCompiler.FullCompiler
import SlispCompiler.Wasm.Contract
import Lean

namespace SlispCompiler.Wasm
open SectorLisp Lean

structure SourceImage where
  root : Ptr
  heap : Array Cell
  atoms : Array Nat
  symbols : SymbolTable

/-- Parse/materialize only. Compilation never executes a Lisp expression. -/
def prepare (text : String) (symbols : SymbolTable := Full.initialSymbols) : Result SourceImage := do
  let tokens ← Full.tokenizeSource text
  let (form,rest) ← parseOne (tokens.length+1) tokens
  if !rest.isEmpty then throw (.invalid "expected one source expression")
  let form ← Full.canonical form
  let (datum,symbols) ← (Full.datumSource (tokens.length+4096) form).run symbols
  let (root,build) ← (materializeDatum datum).run {}
  if symbols.next > 32768 then throw (.capacity "initial atom storage exhausted")
  let mut atoms := Array.replicate 32768 0
  for (byte,index) in (SectorLisp.X86.Binary.bytes.take 471).zipIdx do
    atoms := atoms.set! index byte
  for (offset,name) in symbols.records do
    if offset+name.toList.length+1 > atoms.size then
      throw (.capacity "initial atom storage exhausted")
    for (character,index) in name.toList.zipIdx do
      atoms := atoms.set! (offset+index) character.toNat
    atoms := atoms.set! (offset+name.toList.length) 0
  return ⟨root,build.heap,atoms,symbols⟩

def decode (word : Nat) : Result Ptr :=
  if word < 32768 then .ok (.atom word)
  else if word%4 == 0 then .ok (.cell ((word-32768)/4))
  else .error (.invalid s!"unrepresentable raw word {word}")

def fetch (source : SourceImage) : Ptr → Result Cell
  | .cell index => match source.heap[index]? with
    | some cell => .ok cell
    | none => .error (.invalid s!"invalid heap pointer {index}")
  | .atom offset => do
    if offset+3 ≥ source.atoms.size then throw (.invalid "atomic field outside supplied data")
    return (← decode (source.atoms[offset]!+256*source.atoms[offset+1]!),
            ← decode (source.atoms[offset+2]!+256*source.atoms[offset+3]!))

structure MutationSpec where
  event : Nat
  fieldPath : String
  destPath : String
  deriving FromJson, ToJson

structure Fixture where
  name : String
  expression : String
  input : String := ""
  rootFn : Option Nat := none
  mutations : List MutationSpec := []

private structure FixtureJson where
  name : String
  expression : String
  input : Option String
  rootFn : Option Nat
  mutations : Option (List MutationSpec)
  deriving FromJson

instance : FromJson Fixture where
  fromJson? json := do
    let value : FixtureJson ← fromJson? json
    return ⟨value.name,value.expression,value.input.getD "",value.rootFn,value.mutations.getD []⟩

def walk (source : SourceImage) (root : Ptr) (path : String) : Result Ptr := do
  let mut pointer := root
  for step in path.toList do
    let .cell _ := pointer | throw (.invalid "mutation path reaches an atom")
    let (head,tail) ← fetch source pointer
    pointer ← if step == 'A' then pure head else if step == 'D' then pure tail
      else throw (.invalid "invalid mutation path")
  return pointer

structure Mutation where
  event : Nat
  cell : Nat
  cdr : Bool
  value : Nat
  deriving ToJson

def setup (fixture : Fixture) : Result (SourceImage × List Mutation) := do
  let source ← prepare fixture.expression
  let source : SourceImage ← match fixture.rootFn,source.root with
    | none,_ => pure source
    | some tag,.cell index => do
      let (_,tail) ← fetch source source.root
      pure {source with heap := source.heap.set! index ((← decode tag),tail)}
    | some _,_ => throw (.invalid "rootFn requires an application")
  let mutations ← fixture.mutations.mapM fun spec => do
    let last::rest := spec.fieldPath.toList.reverse | throw (.invalid "empty mutation field path")
    let parent ← walk source source.root (String.ofList rest.reverse)
    let .cell cell := parent | throw (.invalid "mutation field parent is an atom")
    let cdr ← if last == 'A' then pure false else if last == 'D' then pure true
      else throw (.invalid "invalid mutation field")
    return ⟨spec.event,cell,cdr,pointerWord (← walk source source.root spec.destPath)⟩
  if fixture.input.toList.any (fun character => character.toNat > 127) then
    throw (.unsupported "READ accepts ASCII input")
  return (source,mutations)

def metadata (fixture : Fixture) (source : SourceImage) (mutations : List Mutation) : Json :=
  Json.mkObj [("name",toJson fixture.name),("expression",toJson fixture.expression),
    ("root",toJson (pointerWord source.root)),("initial_count",toJson source.heap.size),
    ("finish",toJson source.symbols.next),
    ("initial_heap",toJson (source.heap.toList.map fun (p,q) => [pointerWord p,pointerWord q])),
    ("atoms",toJson (source.atoms.toList.take source.symbols.next)),
    ("symbols",toJson (source.symbols.records.map fun (offset,name) =>
      Json.mkObj [("offset",toJson offset),("name",toJson name)])),
    ("input",toJson (fixture.input.toList.map Char.toNat)),("mutations",toJson mutations),
    ("rules",toJson semanticRules),("errors",toJson errors)]

end SlispCompiler.Wasm
