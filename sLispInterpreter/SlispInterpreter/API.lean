import SlispInterpreter.Parser

namespace SectorLisp.Interpreter
open Lean

structure MutationSpec where
  event : Nat
  fieldPath : String
  destPath : String
  deriving FromJson, ToJson

structure Fixture where
  name : String
  expression : String
  input : String := ""
  output : List Nat := []
  rawAX : Option Nat := none
  result : Option String := none
  rootFn : Option Nat := none
  mutations : List MutationSpec := []
  deriving ToJson

private structure FixtureJson where
  name : String
  expression : String
  input : Option String
  output : Option (List Nat)
  rawAX : Option Nat
  result : Option String
  rootFn : Option Nat
  mutations : Option (List MutationSpec)
  deriving FromJson

instance : FromJson Fixture where
  fromJson? json := do
    let parsed : FixtureJson ← fromJson? json
    return {
      name := parsed.name,expression := parsed.expression,input := parsed.input.getD ""
      output := parsed.output.getD [],rawAX := parsed.rawAX,result := parsed.result
      rootFn := parsed.rootFn,mutations := parsed.mutations.getD []}

def walk (st : State) (root : Ptr) (path : String) : Except String Ptr := do
  let mut p := root
  for c in path.toList do
    let .cell _ := p | throw "mutation path reaches an atom"
    let (head,tail) ← fetchState st p
    p ← if c == 'A' then pure head else if c == 'D' then pure tail
      else throw "invalid mutation path"
  return p

def setup (fixture : Fixture) : Except String (Ptr × State) := do
  let (root,st) ← prepare fixture.expression
  let st ← match fixture.rootFn,root with
    | some tag,.cell i => do
      let (_,tail) ← fetchState st root
      let head ← decodeWord tag
      pure {st with heap := st.heap.set! i (head,tail)}
    | none,_ => pure st
    | some _,_ => throw "rootFn requires an application"
  let mutations ← fixture.mutations.mapM fun spec => do
    let last::rev := spec.fieldPath.toList.reverse | throw "empty mutation field path"
    let parent ← walk st root (String.ofList rev.reverse)
    let .cell cell := parent | throw "mutation field parent is an atom"
    let cdr ← if last == 'A' then pure false else if last == 'D' then pure true
      else throw "invalid mutation field"
    let value ← walk st root spec.destPath
    return ({event := spec.event,cell := cell,cdr := cdr,value := value} : Mutation)
  if fixture.input.toList.any (fun c => c.toNat > 127) then throw "READ accepts ASCII input"
  return (root,{st with keys := fixture.input.toList.map Char.toNat,mutations := mutations})

def wordBytes (word : Nat) : List Nat := [word%256,word/256%256]

def heapBytes (st : State) : List Nat :=
  st.heap.toList.flatMap fun (p,q) => wordBytes (pointerWord p) ++ wordBytes (pointerWord q)

def eventJson : Event → Json
  | .keyboard ascii scan => toJson ([toJson "keyboard",toJson ascii,toJson scan] : List Json)
  | .teletype c page color => toJson ([toJson "teletype",toJson c,toJson page,toJson color] : List Json)

/-- Oracle input is independently parsed Lisp data, with no compiled code. -/
def oracleMetadata (root : Ptr) (st : State) : Json := Id.run do
  let mut rows := (List.range 471).map fun n => Json.mkObj [("offset",toJson n),("byte",toJson st.atoms[n]!)]
  for (offset,name) in st.records do
    if offset ≥ 471 then
      rows := rows ++ (List.range (name.toList.length+1)).map fun n =>
        Json.mkObj [("offset",toJson (offset+n)),("byte",toJson st.atoms[offset+n]!)]
  rows := rows ++ (heapBytes st).zipIdx.map fun (byte,index) =>
    Json.mkObj [("offset",toJson (32768+index)),("byte",toJson byte)]
  return Json.mkObj [("segment",toJson (1984 : Nat)),("code_segment",toJson (1984 : Nat)),
    ("entry",toJson (409 : Nat)),("exit",toJson (65520 : Nat)),
    ("code_start",toJson (4096 : Nat)),("code_bytes",toJson (0 : Nat)),
    ("source_root",toJson (pointerWord root)),("initial_cx",toJson (32768+4*st.heap.size)),
    ("initial_dx",toJson (0 : Nat)),("initial_sp",toJson (32768 : Nat)),
    ("runtime_code",toJson ([] : List Nat)),("data",toJson rows),
    ("symbols",toJson (st.records.map fun (offset,name) => Json.mkObj [("offset",toJson offset),("name",toJson name)]))]

def snapshot (result : Except String Ptr) (st : State) (wantRender : Bool) : Json :=
  Json.mkObj [("status",toJson (match result with | .ok _ => "exit" | .error e => e)),
    ("ax",toJson (result.toOption.map pointerWord)),("cx",toJson (32768+4*st.heap.size)),
    ("bp",toJson st.cache),("heap",toJson (heapBytes st)),("data",toJson (st.atoms.toList.take 4096)),
    ("events",toJson (st.events.map eventJson)),("keys",toJson st.keys),("output",toJson st.output),
    ("steps",toJson st.steps),("finish",toJson st.finish),("rules",toJson st.rules),
    ("render",toJson (if wantRender then result.toOption.bind (fun p => (render st p).toOption) else none))]

def runFixture (fixture : Fixture) : Except String Json := do
  let (root,initial) ← setup fixture
  let (result,final) := (eval silent root (.atom 0)).run initial
  return Json.mkObj [("name",toJson fixture.name),("metadata",oracleMetadata root initial),
    ("initial_atoms",toJson initial.records),("snapshot",snapshot result final fixture.result.isSome)]

def readJson [FromJson α] (path : System.FilePath) : IO α := do
  match Json.parse (← IO.FS.readFile path) >>= fromJson? with
  | .ok value => pure value
  | .error error => throw (IO.userError error)

def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty++"\n")

def batch (requests : System.FilePath) (out : System.FilePath) : IO Unit := do
  let fixtures : List Fixture ← readJson requests
  let mut seen : List String := []
  for fixture in fixtures do
    if seen.contains fixture.name then throw (IO.userError "duplicate batch name")
    unless !fixture.name.isEmpty && fixture.name.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') do
      throw (IO.userError "unsafe batch name")
    seen := fixture.name::seen
  IO.FS.createDirAll out
  let mut count := 0
  for fixture in fixtures do
    match runFixture fixture with
    | .ok json => writeJson (out / (fixture.name++".json")) json
    | .error e => throw (IO.userError s!"{fixture.name}: {e}")
    count := count+1
    if count%50 == 0 then IO.println s!"PASS source evaluation {count}/{fixtures.length}"; (← IO.getStdout).flush

end SectorLisp.Interpreter
