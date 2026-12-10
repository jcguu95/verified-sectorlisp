import SectorLisp.GC
import SectorLisp.X86.Binary
import Lean

namespace SectorLisp.Interpreter
open Lean

/-- Source effects, not CPU instructions or firmware execution. -/
inductive Event where
  | keyboard (ascii scan : Nat)
  | teletype (character page color : Nat)
  deriving Repr, BEq

structure Mutation where
  event : Nat
  cell : Nat
  cdr : Bool
  value : Ptr

structure State where
  heap : Array Cell := #[]
  atoms : Array Nat := Array.replicate 32768 0
  records : List (Nat × String) := []
  finish : Nat := 478
  cache : Nat := 0
  pending : Nat := 0
  keys : List Nat := []
  output : List Nat := []
  events : List Event := []
  rules : List String := []
  mutations : List Mutation := []
  fuel : Nat := 1000000
  steps : Nat := 0
  heapLimit : Nat := 1000000
  atomLimit : Nat := 32768
  deriving Inhabited

abbrev Run (m : Type → Type) := ExceptT String (StateT State m)

instance [Monad m] : Inhabited (Run m α) := ⟨throw "unreachable interpreter default"⟩

structure Console (m : Type → Type) where
  readKey : m (Option Nat)
  writeByte : Nat → m Unit

def silent : Console Id := ⟨none,fun _ => ()⟩

def pointerWord : Ptr → Nat
  | .atom n => n
  | .cell i => 32768+4*i

def decodeWord (n : Nat) : Except String Ptr :=
  if n < 32768 then .ok (.atom n)
  else if (n-32768)%4 == 0 then .ok (.cell ((n-32768)/4))
  else .error s!"unrepresentable raw word {n}"

def tick [Monad m] : Run m Unit := do
  let st ← get
  if st.fuel == 0 then throw "evaluation fuel exhausted"
  set {st with fuel := st.fuel-1,steps := st.steps+1}

def hit [Monad m] (rule : String) : Run m Unit :=
  modify fun st => if st.rules.contains rule then st else {st with rules := rule::st.rules}

def liftResult [Monad m] (result : Except String α) : Run m α :=
  match result with | .ok value => pure value | .error error => throw error

def fetchState (st : State) : Ptr → Except String Cell
  | .cell i => match st.heap[i]? with
    | some cell => .ok cell | none => .error s!"invalid heap pointer {i}"
  | .atom n => do
    if n+3 ≥ st.atoms.size then throw s!"atomic field outside supplied data {n}"
    let p ← decodeWord (st.atoms[n]!+256*st.atoms[n+1]!)
    let q ← decodeWord (st.atoms[n+2]!+256*st.atoms[n+3]!)
    return (p,q)

def fetch [Monad m] (p : Ptr) : Run m Cell := do liftResult (fetchState (← get) p)

def allocate [Monad m] (p q : Ptr) : Run m Ptr := do
  tick
  let st ← get
  if st.heap.size ≥ st.heapLimit then throw "heap capacity exhausted"
  set {st with heap := st.heap.push (p,q)}
  return .cell st.heap.size

def appendName [Monad m] (name : String) (reader : Bool := false) : Run m Ptr := do
  let st ← get
  -- Intern uses raw bytes. BP lookahead can introduce Latin-1 bytes even
  -- when every supplied keyboard key is ASCII; UTF-8 length is incorrect.
  let length := name.toList.length+1
  let found := st.records.find? (fun record => record.2 == name)
  if reader then modify fun st => {st with cache := length}
  if let some (offset,_) := found then hit "intern.existing"; return .atom offset
  hit "intern.new"
  if st.finish+length > st.atomLimit || st.finish+length > st.atoms.size then
    throw "atom storage exhausted"
  let mut atoms := st.atoms
  for (c,index) in name.toList.zipIdx do atoms := atoms.set! (st.finish+index) c.toNat
  atoms := atoms.set! (st.finish+name.toList.length) 0
  modify fun current => {current with
    atoms := atoms
    records := current.records ++ [(st.finish,name)]
    finish := st.finish+length}
  return .atom st.finish

def initialRecords : List (Nat × String) :=
  [(0,"NIL"),(4,"T"),(12,"QUOTE"),(18,"COND"),(23,"READ"),(28,"PRINT"),
   (34,"CAR"),(38,"CDR"),(42,"CONS"),(47,"EQ"),(50,"ATOM"),(471,"LAMBDA")]

/-- The fixed atom-field data is an input constant; these bytes are never executed. -/
def initialState : State := Id.run do
  let mut atoms := Array.replicate 32768 0
  for (byte,index) in (X86.Binary.bytes.take 471).zipIdx do atoms := atoms.set! index byte
  for (c,index) in "LAMBDA".toList.zipIdx do atoms := atoms.set! (471+index) c.toNat
  return {atoms := atoms,records := initialRecords}

def emitEvent [Monad m] (event : Event) : Run m Unit := do
  let st ← get
  let applicable := st.mutations.filter (fun (mutation : Mutation) => mutation.event == st.events.length)
  let mut heap := st.heap
  for mutation in applicable do
    let some (p,q) := heap[mutation.cell]? | throw "mutation outside current heap"
    heap := heap.set! mutation.cell (if mutation.cdr then (p,mutation.value) else (mutation.value,q))
  set {st with heap := heap,events := st.events ++ [event]}

def emitByte [Monad m] (console : Console m) (byte : Nat) : Run m Unit := do
  modify fun st => {st with output := st.output ++ [byte]}
  liftM (console.writeByte byte)
  emitEvent (.teletype byte 0 2)

def emitCharacter [Monad m] (console : Console m) (byte : Nat) : Run m Unit := do
  hit (if byte == 13 then "put.cr" else "put.plain")
  emitByte console byte
  if byte == 13 then emitByte console 10

def readKey [Monad m] (console : Console m) : Run m Nat := do
  let st ← get
  let key ← match st.keys with
    | key::rest => modify (fun st => {st with keys := rest}); pure (some key)
    | [] => liftM console.readKey
  let some key := key | throw "EOF during READ"
  if key > 127 then throw "READ accepts ASCII input"
  modify fun st => {st with cache := key}
  emitEvent (.keyboard key 0)
  emitCharacter console key
  return if key == 13 then 10 else key

partial def scanToken [Monad m] (console : Console m) (token : List Nat := []) : Run m (List Nat) := do
  tick
  let old := (← get).pending
  let token := if old > 32 then token ++ [old] else token
  let key ← readKey console
  modify fun st => {st with pending := key}
  if old ≤ 32 then hit "scan.space"; scanToken console token
  else if key > 41 && old > 41 then hit "scan.join"; scanToken console token else
    hit "scan.stop"
    if token.isEmpty then throw "empty reader token" else return token

mutual
  partial def readObject [Monad m] (console : Console m) (token : List Nat) : Run m Ptr := do
    tick
    if token == [40] then hit "read.list"; readList console
    else hit "read.atom"; appendName (String.ofList (token.map Char.ofNat)) true

  partial def readList [Monad m] (console : Console m) : Run m Ptr := do
    tick
    let token ← scanToken console
    if token == [41] then hit "read.close"; return .atom 0
    hit "read.cons"
    let head ← readObject console token
    let tail ← readList console
    allocate head tail
end

def readValue [Monad m] (console : Console m) : Run m Ptr := do
  modify fun st => {st with pending := st.cache%256}
  readObject console (← scanToken console)

structure PrintRegisters where
  ax : Nat
  dx : Nat

def putCharacter [Monad m] (console : Console m) (registers : PrintRegisters)
    (byte : Nat) : Run m PrintRegisters := do
  emitCharacter console byte
  return ⟨registers.dx,3584+(if byte == 13 then 10 else byte)⟩

partial def printName [Monad m] (console : Console m) (offset : Nat)
    (registers : PrintRegisters) : Run m PrintRegisters := do
  tick
  let st ← get
  let some byte := st.atoms[offset]? | throw "unterminated atom name"
  if byte == 0 then return {registers with ax := registers.ax/256*256}
  printName console (offset+1) (← putCharacter console registers byte)

mutual
  partial def printObject [Monad m] (console : Console m) (p : Ptr)
      (registers : PrintRegisters) : Run m PrintRegisters := do
    tick
    match p with
    | .atom offset => hit "print.atom"; printName console offset registers
    | .cell address => printList console address 40 registers

  partial def printList [Monad m] (console : Console m) (address marker : Nat)
      (registers : PrintRegisters) : Run m PrintRegisters := do
    tick
    let (head,savedTail) ← fetch (.cell address)
    let middle ← printObject console head (← putCharacter console registers marker)
    match savedTail with
    | .cell tail => hit "print.cons"; printList console tail 32 middle
    | .atom 0 => hit "print.proper"; putCharacter console middle 41
    | tail =>
      hit "print.dotted"
      let tailOut ← printObject console tail (← putCharacter console middle 249)
      putCharacter console tailOut 41
end

partial def assoc [Monad m] (name environment : Ptr) : Run m Ptr := do
  tick
  if environment = .atom 0 then throw "unbound variable"
  let .cell _ := environment | throw "invalid association list"
  let (binding,tail) ← fetch environment
  let .cell _ := binding | throw "invalid binding"
  let (key,value) ← fetch binding
  if key = name then hit "assoc.found"; return value else hit "assoc.skip"; assoc name tail

partial def pairlis [Monad m] (parameters values environment : Ptr) : Run m Ptr := do
  tick
  if parameters = .atom 0 then hit "pairlis.nil"; return environment
  hit "pairlis.cons"
  let .cell _ := parameters | throw "invalid parameter list"
  let .cell _ := values | throw "insufficient argument list"
  let (name,parameters) ← fetch parameters
  let (value,values) ← fetch values
  let binding ← allocate name value
  let extended ← allocate binding environment
  pairlis parameters values extended

/-- Car-first copying deliberately preserves the original duplication policy. -/
partial def copy [Monad m] (source : Array Cell) (mark base : Nat) (p : Ptr) : Run m Ptr := do
  tick
  match p with
  | .atom _ => hit "gc.atom"; return p
  | .cell address =>
    if address < mark then hit "gc.old"; return p
    hit "gc.copy"
    let some (head,tail) := source[address]? | throw "invalid GC source pointer"
    let head ← copy source mark base head
    let tail ← copy source mark base tail
    let index := (← get).heap.size
    let _ ← allocate head tail
    return .cell (mark+index-base)

def collect [Monad m] (mark : Nat) (root : Ptr) : Run m Ptr := do
  let source := (← get).heap
  let base := source.size
  let root ← copy source mark base root
  modify fun st => {st with heap := source.extract 0 mark ++ st.heap.extract base st.heap.size}
  return root

mutual
  partial def eval [Monad m] (console : Console m) (expression environment : Ptr) : Run m Ptr := do
    tick
    match expression with
    | .atom 0 => hit "eval.nil"; return .atom 0
    | .atom _ => hit "eval.symbol"; assoc expression environment
    | .cell _ =>
      let (function,arguments) ← fetch expression
      if function = .atom 12 then hit "eval.quote"; return (← fetch arguments).1
      if function = .atom 18 then hit "eval.cond"; return ← evcon console arguments environment
      hit "eval.application"
      let mark := (← get).heap.size
      let values ← evlis console arguments environment
      let result ← apply console function values environment
      collect mark result

  partial def evlis [Monad m] (console : Console m) (arguments environment : Ptr) : Run m Ptr := do
    tick
    if arguments = .atom 0 then hit "evlis.nil"; return .atom 0
    hit "evlis.cons"
    let (expression,savedTail) ← fetch arguments
    let value ← eval console expression environment
    let values ← evlis console savedTail environment
    allocate value values

  partial def evcon [Monad m] (console : Console m) (clauses environment : Ptr) : Run m Ptr := do
    tick
    if clauses = .atom 0 then throw "no COND clause selected"
    let (clause,_) ← fetch clauses
    let (test,_) ← fetch clause
    let predicate ← eval console test environment
    let (currentClause,currentTail) ← fetch clauses
    if predicate = .atom 0 then hit "evcon.skipped"; evcon console currentTail environment else
      hit "evcon.selected"
      let (_,bodyTail) ← fetch currentClause
      eval console (← fetch bodyTail).1 environment

  partial def apply [Monad m] (console : Console m) (function arguments environment : Ptr) : Run m Ptr := do
    tick
    match function with
    | .cell _ =>
      hit "apply.anonymous"
      let (_,functionTail) ← fetch function
      let (parameters,_) ← fetch functionTail
      let extended ← pairlis parameters arguments environment
      let (_,bodyTail) ← fetch functionTail
      eval console (← fetch bodyTail).1 extended
    | .atom symbol =>
      if symbol > 50 then hit "apply.resolve"; return ← apply console (← assoc function environment) arguments environment
      let (p,tail) ← fetch arguments
      if symbol == 50 then hit "apply.atom"; return match p with | .atom _ => .atom 4 | .cell _ => .atom 0
      if symbol == 23 then hit "apply.read"; return ← readValue console
      if symbol == 28 then
        hit "apply.print"
        let registers : PrintRegisters := ⟨28,pointerWord environment%65536⟩
        let registers ← if arguments = .atom 0 then putCharacter console registers 13 else pure registers
        let output ← printObject console p registers
        liftResult (decodeWord output.ax)
      else if symbol == 34 then hit "apply.car"; return (← fetch p).1
      else if symbol < 42 then hit "apply.cdr"; return (← fetch p).2
      else
        let (q,_) ← fetch tail
        if symbol == 42 then hit "apply.cons"; allocate p q else
          hit "apply.eq"
          return if p = q then .atom 4 else .atom 0
end

partial def render (st : State) (p : Ptr) (fuel : Nat := 4096) : Except String String := do
  if fuel == 0 then throw "result rendering fuel exhausted"
  match p with
  | .atom 0 => return "NIL"
  | .atom offset =>
    let mut text := ""
    for index in List.range (st.atoms.size-offset) do
      let byte := st.atoms[offset+index]!
      if byte == 0 then return if text.isEmpty then s!"#<raw {offset}>" else text
      text := text.push (Char.ofNat byte)
    throw "unterminated result name"
  | .cell _ =>
    let (p,q) ← fetchState st p
    return "("++(← render st p (fuel-1))++" . "++(← render st q (fuel-1))++")"

end SectorLisp.Interpreter
