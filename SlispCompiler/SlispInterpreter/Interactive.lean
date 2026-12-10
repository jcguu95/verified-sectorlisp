import SlispInterpreter.API

namespace SectorLisp.Interpreter

/-- Commands and program READ consume the same buffered input stream. -/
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
  | incomplete
  | source (text : String)

partial def readForm (input : Input) (output : IO.FS.Stream)
    (text : String := "") (depth : Int := 0) : IO Form := do
  let some line ← input.line | return if text.isEmpty then .end else .incomplete
  if text.isEmpty && line.trimAscii.toString.isEmpty then return ← readForm input output
  let text := text++line++"\n"
  let depth := line.toList.foldl (fun d c => if c == '(' then d+1 else if c == ')' then d-1 else d) depth
  if depth ≤ 0 then return .source text
  output.putStr "... "
  output.flush
  readForm input output text depth

def ioConsole (input : Input) (output : IO.FS.Stream) : Console IO :=
  {readKey := do return (← input.next).map Char.toNat,
   writeByte := fun byte => do output.write (ByteArray.mk #[UInt8.ofNat byte]); output.flush}

partial def loop (input : Input) (output errors : IO.FS.Stream) (state : State) : IO Unit := do
  output.putStr "slisp> "
  output.flush
  match ← readForm input output with
  | .end => output.putStrLn ""; output.flush
  | .incomplete => errors.putStrLn "input error: EOF inside expression"; errors.flush
  | .source text =>
    match prepare text state with
    | .error e =>
      errors.putStrLn s!"input error: {e}"
      errors.flush
      loop input output errors state
    | .ok (root,initial) =>
      let (result,final) ← (eval (ioConsole input output) root (.atom 0)).run initial
      match result with
      | .ok p =>
        let text := match render final p with | .ok s => s | .error _ => s!"#<raw {pointerWord p}>"
        output.putStrLn s!"=> {text}"
        output.flush
      | .error e => errors.putStrLn s!"evaluation error: {e}"; errors.flush
      -- Completed Intern operations persist even if evaluation later fails.
      -- Cons cells, bindings, BP/token lookahead and diagnostic history reset.
      loop input output errors {final with
        heap := #[],keys := [],output := [],events := [],mutations := [],rules := []
        cache := 0,pending := 0,fuel := 1000000,steps := 0}

def repl : IO Unit := do
  let input : Input := ⟨← IO.getStdin,← IO.mkRef []⟩
  loop input (← IO.getStdout) (← IO.getStderr) initialState

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--batch",requests,out] => batch requests out
    | ["--fixture",path] =>
      let fixture : Fixture ← readJson path
      match runFixture fixture with
      | .ok value => IO.println value.pretty
      | .error e => throw (IO.userError e)
    | ["--eval",text] =>
      let (root,st) ← match prepare text with | .ok v => pure v | .error e => throw (IO.userError e)
      let input : Input := ⟨← IO.getStdin,← IO.mkRef []⟩
      let (result,final) ← (eval (ioConsole input (← IO.getStdout)) root (.atom 0)).run st
      let p ← match result with | .ok p => pure p | .error e => throw (IO.userError e)
      IO.println (match render final p with | .ok s => s | .error _ => s!"#<raw {pointerWord p}>")
    | [] => repl
    | _ => throw (IO.userError "usage: SourceMain [--eval SOURCE | --fixture FILE | --batch REQUESTS OUT]")
    return 0
  catch e => (← IO.getStderr).putStrLn e.toString; return 1

end SectorLisp.Interpreter
