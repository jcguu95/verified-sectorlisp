import SlispCompiler.X86Memory
import SectorLisp.X86.BiosEnvironment
import Lean

namespace SlispCompiler.X86Interpreter
open SectorLisp.X86 Lean

structure ByteWrite where
  offset : Nat
  byte : Nat
  deriving FromJson, ToJson

/-- Loaded real-mode program contract. No Lisp AST or compiler is needed. -/
structure Manifest where
  segment : Nat
  code_segment : Nat
  entry : Nat
  code_start : Nat
  code_bytes : Nat
  exit : Nat
  initial_cx : Nat
  initial_dx : Nat
  initial_sp : Nat
  source_root : Nat
  heap_error : Option Nat
  stack_error : Option Nat
  symbol_error : Option Nat
  runtime_code : List ByteWrite
  data : List ByteWrite
  deriving FromJson, ToJson

structure MutationSpec where
  event : Nat
  fieldPath : String
  destPath : String
  deriving FromJson, ToJson

structure Mutation where
  event : Nat
  offset : Nat
  value : Word

structure Machine where
  state : State
  cache : MemoryCache
  world : BiosWorld
  events : List BiosEvent
  instructions : Nat

structure Outcome where
  machine : Machine
  reason : String

def load (manifest : Manifest) (code : ByteArray) (input : String := "") :
    Except String Machine := do
  for value in [manifest.segment,manifest.code_segment,manifest.code_start,manifest.entry,manifest.exit,
      manifest.initial_cx,manifest.initial_dx,manifest.initial_sp,manifest.source_root] ++
      manifest.heap_error.toList ++ manifest.stack_error.toList ++ manifest.symbol_error.toList do
    if value ≥ 65536 then throw "manifest word outside 16-bit range"
  if code.size != manifest.code_bytes then throw "binary length does not match metadata"
  if manifest.code_start+code.size > 65536 then throw "code exceeds one 16-bit segment"
  let mut table : Std.HashMap Nat Byte := {}
  for write in manifest.data do
    if write.offset ≥ 65536 || write.byte > 255 then throw "invalid data byte write"
    let address := physical (BitVec.ofNat 16 manifest.segment) (BitVec.ofNat 16 write.offset)
    table := table.insert address.toNat (BitVec.ofNat 8 write.byte)
  for write in manifest.runtime_code do
    if write.offset ≥ 65536 || write.byte > 255 then throw "invalid runtime byte write"
    let address := physical (BitVec.ofNat 16 manifest.code_segment) (BitVec.ofNat 16 write.offset)
    table := table.insert address.toNat (BitVec.ofNat 8 write.byte)
  for (byte,index) in code.toList.zipIdx do
    let address := physical (BitVec.ofNat 16 manifest.code_segment)
      (BitVec.ofNat 16 (manifest.code_start+index))
    table := table.insert address.toNat (BitVec.ofNat 8 byte.toNat)
  -- Declared BIOS profile: each service returns through a real IRET stub.
  for (vector,offset) in [(16,512),(22,256)] do
    for (byte,index) in [offset%256,offset/256,0,240].zipIdx do
      table := table.insert (4*vector+index) (BitVec.ofNat 8 byte)
    table := table.insert (983040+offset) 0xcf
  let cache : MemoryCache := ⟨fun _ => 0,table⟩
  let st : State := {
    regs := fun r => match r with
      | .cx => BitVec.ofNat 16 manifest.initial_cx
      | .dx => BitVec.ofNat 16 manifest.initial_dx
      | .sp => BitVec.ofNat 16 manifest.initial_sp
      | _ => 0
    segments := fun s => BitVec.ofNat 16
      (if s = .cs then manifest.code_segment else manifest.segment)
    ip := BitVec.ofNat 16 manifest.entry
    flags := ⟨false,false,false,false,false,false,false,false,false⟩
    memory := cache.memory }
  let world : BiosWorld := ⟨input.toList.map (fun c => ⟨0,BitVec.ofNat 8 c.toNat⟩),[]⟩
  return ⟨st,cache,world,[],0⟩

def walk (manifest : Manifest) (st : State) (path : String) : Except String Word := do
  let mut pointer := BitVec.ofNat 16 manifest.source_root
  for character in path.toList do
    if pointer.toNat < 32768 || (pointer.toNat-32768)%4 != 0 ||
        pointer.toNat+4 > manifest.initial_cx then throw "mutation path outside source cells"
    let delta ← if character == 'A' then pure 0 else if character == 'D' then pure 2
      else throw "mutation paths use A and D"
    pointer := read16 st.memory (physical (st.segments .ds) (pointer+BitVec.ofNat 16 delta))
  return pointer

def resolveMutations (manifest : Manifest) (machine : Machine)
    (specifications : List MutationSpec) : Except String (List Mutation) :=
  specifications.mapM fun specification => do
    let field::parent := specification.fieldPath.toList.reverse | throw "empty mutation field path"
    let pointer ← walk manifest machine.state (String.ofList parent.reverse)
    if pointer.toNat < 32768 || (pointer.toNat-32768)%4 != 0 ||
        pointer.toNat+4 > manifest.initial_cx then throw "mutation parent outside source cells"
    let delta ← if field == 'A' then pure 0 else if field == 'D' then pure 2
      else throw "mutation fields use A and D"
    return ⟨specification.event,pointer.toNat+delta,
      ← walk manifest machine.state specification.destPath⟩

/-- One decoded CPU instruction, with an explicit preserving BIOS service. -/
def step (machine : Machine) (mutations : List Mutation := [])
    (auxiliary : Bool := false) : Except String Machine := do
  let st := machine.state
  let some (instruction,length) := ArchitectureCore.decode (fetch st)
    | throw "unsupported-instruction"
  let (next,world,events) ← match instruction with
    | .base instruction => pure (RuntimeCore.execute auxiliary instruction length st,machine.world,machine.events)
    | .iret => pure (iretData st,machine.world,machine.events)
    | .interrupt vector => do
      let entered := interruptData st vector length (encodeFlags st.flags)
      if vector == 22 then
        if readByteReg st .ah != 0 then throw "unsupported-keyboard-service"
        let key::remaining := machine.world.keys | throw "keyboard-eof"
        pure (setReg entered .ax key.word,{machine.world with keys := remaining},
          machine.events ++ [.keyboard key])
      else if vector == 16 then
        if readByteReg st .ah != 14 then throw "unsupported-video-service"
        let request := teletypeRequest st
        pure (entered,{machine.world with teletype := machine.world.teletype ++ [request]},
          machine.events ++ [.teletype request])
      else throw "unsupported-bios-vector"
  let applicable : List Mutation := match instruction with
    | .interrupt _ => mutations.filter (fun (mutation : Mutation) => mutation.event == events.length-1)
    | _ => []
  let next := applicable.foldl (fun (state : State) (mutation : Mutation) =>
    storeWord state .ds (BitVec.ofNat 16 mutation.offset) mutation.value) next
  let addresses := architectureWrites st instruction ++ applicable.flatMap (fun (mutation : Mutation) =>
    wordAddresses (physical (next.segments .ds) (BitVec.ofNat 16 mutation.offset)))
  let (cache,updated) := cacheOutput machine.cache addresses next
  return ⟨updated,cache,world,events,machine.instructions+1⟩

def terminal (manifest : Manifest) (machine : Machine) : Option String :=
  if machine.state.segments .cs != BitVec.ofNat 16 manifest.code_segment then none
  else if machine.state.ip.toNat == manifest.exit then some "exit"
  else if manifest.heap_error.any (fun offset => machine.state.ip.toNat == offset) then some "heap"
  else if manifest.stack_error.any (fun offset => machine.state.ip.toNat == offset) then some "stack"
  else if manifest.symbol_error.any (fun offset => machine.state.ip.toNat == offset) then some "symbol"
  else none

def run (manifest : Manifest) (mutations : List Mutation := [])
    (auxiliary : Bool := false) : Nat → Machine → Outcome
  | fuel,machine => match terminal manifest machine with
    | some reason => ⟨machine,reason⟩
    | none => match fuel with
      | 0 => ⟨machine,"fuel"⟩
      | remaining+1 => match step machine mutations auxiliary with
        | .error reason => ⟨machine,reason⟩
        | .ok next => run manifest mutations auxiliary remaining next

def snapshot (manifest : Manifest) (code : ByteArray) (outcome : Outcome) : Json := Id.run do
  let st := outcome.machine.state
  let data := (List.range 4096).map (fun offset =>
    (st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))).toNat)
  let frontier := (st.regs .cx).toNat
  let heap := (List.range (if frontier ≥ 32768 then frontier-32768 else 0)).map (fun index =>
    (st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (32768+index)))).toNat)
  let events := outcome.machine.events.map fun event => match event with
    | .keyboard key => toJson [toJson "keyboard",toJson key.ascii.toNat,toJson key.scan.toNat]
    | .teletype request => toJson [toJson "teletype",toJson request.character.toNat,
        toJson request.page.toNat,toJson request.color.toNat]
  let preserved := code.toList.zipIdx.all (fun (byte,index) =>
    st.memory (physical (BitVec.ofNat 16 manifest.code_segment)
      (BitVec.ofNat 16 (manifest.code_start+index))) == BitVec.ofNat 8 byte.toNat)
  let registers := [("ax",Reg.ax),("cx",.cx),("dx",.dx),("bx",.bx),
    ("sp",.sp),("bp",.bp),("si",.si),("di",.di)].map (fun (name,register) =>
      (name,toJson (st.regs register).toNat))
  let segments := [("cs",Segment.cs),("ds",.ds),("es",.es),("ss",.ss)].map
    (fun (name,segment) => (name,toJson (st.segments segment).toNat))
  return Json.mkObj (registers ++ segments ++ [
    ("status",toJson outcome.reason),("ip",toJson st.ip.toNat),
    ("instructions",toJson outcome.machine.instructions),
    ("data",toJson data),("heap",toJson heap),("events",toJson events),
    ("keys",toJson (outcome.machine.world.keys.map (fun key => key.ascii.toNat))),
    ("output",toJson (outcome.machine.world.teletype.map (fun request => request.character.toNat))),
    ("code_preserved",toJson preserved),
    ("flags",Json.mkObj [("cf",toJson st.flags.carry),("pf",toJson st.flags.parity),
      ("zf",toJson st.flags.zero),("sf",toJson st.flags.sign),
      ("of",toJson st.flags.overflow),("df",toJson st.flags.direction)])])

structure Request where
  name : String
  binary : String
  metadata : String
  input : String
  mutations : List MutationSpec
  deriving FromJson

def readJson [FromJson α] (path : String) : IO α := do
  match Json.parse (← IO.FS.readFile path) >>= fromJson? with
  | .ok value => return value
  | .error error => throw (IO.userError s!"{path}: {error}")

def executeRequest (request : Request) : IO Json := do
  let manifest : Manifest ← readJson request.metadata
  let code ← IO.FS.readBinFile request.binary
  let machine ← match load manifest code request.input with
    | .ok machine => pure machine
    | .error error => throw (IO.userError error)
  let mutations ← match resolveMutations manifest machine request.mutations with
    | .ok mutations => pure mutations
    | .error error => throw (IO.userError error)
  return snapshot manifest code (run manifest mutations false 1000000 machine)

structure InputFixture where
  input : Option String
  mutations : Option (List MutationSpec)
  deriving FromJson

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--batch",path,directory] =>
      let requests : List Request ← readJson path
      IO.FS.createDirAll directory
      for request in requests do
        unless !request.name.isEmpty && request.name.toList.all
            (fun c => c.isAlphanum || c == '-' || c == '_') do
          throw (IO.userError "batch names use letters, digits, hyphens and underscores")
        IO.FS.writeFile s!"{directory}/{request.name}.json" ((← executeRequest request).compress++"\n")
      (← IO.getStdout).putStrLn s!"EXECUTED {requests.length} MACHINE-CODE ARTIFACTS IN LEAN"
      return 0
    | binary::metadata::rest =>
      let fixture : InputFixture ← match rest with
        | [] => pure ⟨none,none⟩
        | [path] => readJson path
        | _ => throw (IO.userError "usage: x86-run BINARY METADATA [INPUT.json]")
      let output ← executeRequest ⟨"program",binary,metadata,fixture.input.getD "",fixture.mutations.getD []⟩
      (← IO.getStdout).putStrLn output.compress
      return 0
    | _ =>
      (← IO.getStderr).putStrLn "usage: x86-run BINARY METADATA [INPUT.json]; or --batch REQUESTS.json DIRECTORY"
      return 2
  catch error =>
    (← IO.getStderr).putStrLn s!"interpreter input error: {error}"
    return 1

end SlispCompiler.X86Interpreter
