import SlispCompiler.FullCompiler
import SlispCompiler.BiosHarness

namespace SlispCompiler.Repl
open SectorLisp SectorLisp.X86

/-- Host interaction only. The machine still executes INT and the handler's
    IRET; this supplies the declared preserving firmware service. -/
structure Console where
  readKey : IO (Option Char)
  writeByte : Byte → IO Unit

partial def executeLoop (image : Image) (console : Console) (fuel : Nat)
    (cache : MemoryCache) (st : State) (world : BiosWorld)
    (events : List BiosEvent) (count : Nat) : IO (Except String BiosExecution) := do
  if st.segments .cs == BitVec.ofNat 16 image.executionSegment then
    if st.ip.toNat == image.exit then
      if st.regs .sp != BitVec.ofNat 16 image.layout.stackTop then
        return .error "unbalanced machine stack"
      return .ok ⟨st,world,events,count⟩
    if st.ip.toNat == image.heapError then return .error "heap exhausted"
    if st.ip.toNat == image.stackError then return .error "stack exhausted"
    if image.symbolError.any (fun offset => st.ip.toNat == offset) then
      return .error "symbol storage exhausted"
  if fuel == 0 then return .error "instruction fuel exhausted"
  if (st.regs .sp).toNat < image.layout.stackBottom then return .error "stack exhausted"
  let some (instruction,length) := ArchitectureCore.decode (fetch st)
    | return .error s!"instruction decoding failed at {st.ip.toNat}"
  let mut next := st
  let mut world := world
  let mut events := events
  match instruction with
  | .base instruction => next := RuntimeCore.execute false instruction length st
  | .iret => next := iretData st
  | .interrupt vector =>
    next := interruptData st vector length (encodeFlags st.flags)
    if vector == 22 then
      if readByteReg st .ah != 0 then return .error "unsupported keyboard service"
      let some character ← console.readKey | return .error "EOF during READ"
      if character.toNat > 127 then return .error "keyboard input accepts ASCII characters"
      let key : BiosKey := ⟨0,BitVec.ofNat 8 character.toNat⟩
      next := setReg next .ax key.word
      events := events ++ [.keyboard key]
    else if vector == 16 then
      if readByteReg st .ah != 14 then return .error "unsupported video service"
      let request := teletypeRequest st
      console.writeByte request.character
      world := {world with teletype := world.teletype ++ [request]}
      events := events ++ [.teletype request]
    else return .error "unsupported BIOS vector"
  let (updatedCache,updatedState) := cacheOutput cache (architectureWrites st instruction) next
  executeLoop image console (fuel-1) updatedCache updatedState world events (count+1)

def execute (image : Image) (console : Console) (fuel : Nat := 500000) :
    IO (Except String BiosExecution) := do
  let initial := loadBiosImage image
  let cache := initialMemoryCache image initial
  executeLoop image console fuel cache (flatRegisters (setMemory initial cache.memory)) ⟨[],[]⟩ [] 0

/-- Names appended by the compiled program's READ join the host compiler's
    next symbol table. No cons cell or dynamic binding crosses a round. -/
def symbolsAfter (image : Image) (st : State) : Except String SymbolTable := do
  let mut records := Full.initialSymbols.records.filter (fun p => p.1 < 471)
  let mut offset := 471
  for _ in List.range image.layout.symbolLimit do
    if offset == image.layout.symbolLimit then return {records := records,next := offset}
    if offset ≥ image.layout.symbolLimit then throw "unterminated symbol table"
    let byte := st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))
    if byte == 0 then return {records := records,next := offset}
    let mut name := ""
    let start := offset
    let mut terminated := false
    for _ in List.range (image.layout.symbolLimit-offset) do
      let byte := st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))
      offset := offset+1
      if byte == 0 then terminated := true; break
      if byte.toNat > 127 then throw "non-ASCII atom name"
      name := name.push (Char.ofNat byte.toNat)
    unless terminated do throw "unterminated atom name"
    records := records ++ [(start,name)]
  throw "symbol table exhausted"

structure Input where
  stream : IO.FS.Stream
  pending : IO.Ref (List Char)

def Input.next (input : Input) : IO (Option Char) := do
  let mut pending ← input.pending.get
  if pending.isEmpty then pending := (← input.stream.getLine).toList
  match pending with
  | [] => return none
  | c::rest => input.pending.set rest; return some c

partial def Input.line (input : Input) (text : String := "") : IO (Option String) := do
  match ← input.next with
  | none => return if text.isEmpty then none else some text
  | some '\n' => return some text
  | some c => input.line (text.push c)

inductive Form where
  | end
  | source : String → Form
  | incomplete : Form

partial def readForm (input : Input) (output : IO.FS.Stream)
    (text : String := "") (depth : Int := 0) : IO Form := do
  let some line ← input.line
    | return if text.isEmpty then .end else .incomplete
  if text.isEmpty && line.trimAscii.toString.isEmpty then return ← readForm input output
  let text := text ++ line ++ "\n"
  let depth := line.toList.foldl (fun d c =>
    if c == '(' then d+1 else if c == ')' then d-1 else d) depth
  if depth ≤ 0 then return .source text
  output.putStr "... "
  output.flush
  readForm input output text depth

def resultText (execution : BiosExecution) : String :=
  match decodePointer (execution.state.regs .ax) >>= renderRaw execution.state with
  | .ok text => if text.isEmpty then s!"#<raw AX={(execution.state.regs .ax).toNat}>" else text
  | .error _ => s!"#<raw AX={(execution.state.regs .ax).toNat}>"

partial def loop (input : Input) (output errors : IO.FS.Stream)
    (symbols : SymbolTable) : IO Unit := do
  output.putStr "slisp> "
  output.flush
  match ← readForm input output with
  | .end => output.putStrLn ""
  | .incomplete => errors.putStrLn "input error: EOF inside expression"
  | .source text =>
    let mut nextSymbols := symbols
    match Full.compileWithSymbols text symbols with
    | .error error => errors.putStrLn s!"compile error: {repr error}"
    | .ok image =>
      let console : Console := {
        readKey := do
          let key ← input.next
          return key.map (fun c => if c == '\n' then '\r' else c)
        writeByte := fun byte => do
          output.putStr (String.singleton (Char.ofNat byte.toNat))
          output.flush }
      match ← execute image console with
      | .error error => errors.putStrLn s!"execution error: {error}"
      | .ok execution =>
        if execution.world.teletype.getLast?.any (fun request => request.character != 10) then
          output.putStrLn ""
        output.putStrLn s!"=> {resultText execution}"
        match symbolsAfter image execution.state with
        | .ok table => nextSymbols := table
        | .error error => errors.putStrLn s!"symbol error: {error}"
    errors.flush
    loop input output errors nextSymbols

/-- Interactive host entry. The standalone launcher only delegates here. -/
def main : IO Unit := do
  let input : Input := ⟨← IO.getStdin,← IO.mkRef []⟩
  loop input (← IO.getStdout) (← IO.getStderr) Full.initialSymbols

end SlispCompiler.Repl
