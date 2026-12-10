import SlispInterpreter.Core

namespace SectorLisp.Interpreter

inductive Syntax where
  | atom (name : String)
  | list (items : List Syntax)
  deriving Repr

def tokenize (text : String) : Except String (List String) := do
  let mut tokens := []
  let mut word := ""
  for c in text.toList do
    if c.toNat > 127 then throw "source accepts ASCII input"
    if c.toNat ≤ 41 then
      if !word.isEmpty then tokens := word::tokens; word := ""
      if c.toNat > 32 then tokens := String.singleton c::tokens
    else word := word.push c
  if !word.isEmpty then tokens := word::tokens
  return tokens.reverse

mutual
  def parseOne : Nat → List String → Except String (Syntax × List String)
    | 0,_ => .error "parser depth exhausted"
    | _+1,[] => .error "unexpected EOF in source"
    | fuel+1,"("::rest => do
      let (items,rest) ← parseList fuel rest
      return (.list items,rest)
    | _+1,")"::_ => .error "unexpected closing parenthesis"
    | _+1,name::rest => .ok (.atom name,rest)

  def parseList : Nat → List String → Except String (List Syntax × List String)
    | 0,_ => .error "parser depth exhausted"
    | _+1,[] => .error "unclosed source list"
    | _+1,")"::rest => .ok ([],rest)
    | fuel+1,tokens => do
      let (head,rest) ← parseOne fuel tokens
      let (tail,rest) ← parseList fuel rest
      return (head::tail,rest)
end

/-- Compatibility host container, lowered before source evaluation. -/
def canonical (form : Syntax) : Except String Syntax := do
  match form with
  | .list [.atom "PROGRAM",.list definitions,body] =>
    let definitions ← definitions.mapM fun definition => match definition with
      | .list [.atom name,.list parameters,body] => pure (name,parameters,body)
      | _ => throw "PROGRAM definition needs (NAME (PARAMETERS...) BODY)"
    let function := Syntax.list [.atom "LAMBDA",.list (definitions.map (fun d => .atom d.1)),body]
    let arguments := definitions.map fun (_,parameters,body) =>
      Syntax.list [.atom "QUOTE",.list [.atom "LAMBDA",.list parameters,body]]
    return .list (function::arguments)
  | _ => return form

mutual
  def materialize : Nat → Syntax → Run Id Ptr
    | 0,_ => throw "source nesting exhausted"
    | _+1,.atom name => appendName name
    | fuel+1,.list items => materializeList fuel items

  def materializeList : Nat → List Syntax → Run Id Ptr
    | 0,_ => throw "source nesting exhausted"
    | _+1,[] => pure (.atom 0)
    | fuel+1,head::tail => do
      let head ← materialize fuel head
      let tail ← materializeList fuel tail
      allocate head tail
end

def prepare (text : String) (state : State := initialState) : Except String (Ptr × State) := do
  let tokens ← tokenize text
  let (form,rest) ← parseOne (tokens.length+1) tokens
  if !rest.isEmpty then throw "expected one source expression"
  let form ← canonical form
  let fresh := {state with
    heap := #[],keys := [],output := [],events := [],rules := [],mutations := []
    cache := 0,pending := 0,fuel := 1000000,steps := 0}
  let (result,state) := (materialize (tokens.length+4096) form).run fresh
  let root ← result
  return (root,{state with fuel := 1000000,steps := 0,rules := []})

end SectorLisp.Interpreter
