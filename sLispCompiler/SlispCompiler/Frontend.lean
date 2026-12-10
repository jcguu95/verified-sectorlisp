import SlispCompiler.Types

namespace SlispCompiler

inductive Sexp where
  | atom : String → Sexp
  | list : List Sexp → Sexp
  deriving Repr

def tokenize (text : String) : Result (List String) := do
  let mut tokens := []
  let mut word := ""
  let mut comment := false
  for c in text.toList do
    if comment then
      if c == '\n' then comment := false
    else if c == ';' then
      if !word.isEmpty then tokens := word::tokens; word := ""
      comment := true
    else if c.isWhitespace || c == '(' || c == ')' then
      if !word.isEmpty then tokens := word::tokens; word := ""
      if c == '(' || c == ')' then tokens := String.singleton c::tokens
    else if c == '"' || c == '\'' then
      throw (.unsupported "strings and quote shorthand are unsupported; use QUOTE")
    else if c.toNat > 127 then
      throw (.unsupported "the first frontend accepts ASCII symbols")
    else word := word.push c.toUpper
  if !word.isEmpty then tokens := word::tokens
  return tokens.reverse

mutual
  def parseOne : Nat → List String → Result (Sexp × List String)
    | 0, _ => .error (.capacity "parser depth exceeded")
    | _+1, [] => .error (.invalid "unexpected end of input")
    | fuel+1, "("::rest => do
      let (items,rest) ← parseList fuel rest
      return (.list items,rest)
    | _+1, ")"::_ => .error (.invalid "unexpected closing parenthesis")
    | _+1, token::rest => .ok (.atom token,rest)

  def parseList : Nat → List String → Result (List Sexp × List String)
    | 0, _ => .error (.capacity "parser depth exceeded")
    | _+1, [] => .error (.invalid "unclosed list")
    | _+1, ")"::rest => .ok ([],rest)
    | fuel+1, tokens => do
      let (item,rest) ← parseOne fuel tokens
      let (items,rest) ← parseList fuel rest
      return (item::items,rest)
end

def builtinSymbols : List (Nat × String) :=
  [(0,"NIL"),(4,"T"),(12,"QUOTE"),(18,"COND"),(23,"READ"),(28,"PRINT"),
   (34,"CAR"),(38,"CDR"),(42,"CONS"),(47,"EQ"),(50,"ATOM"),(512,"LAMBDA")]

structure SymbolTable where
  records : List (Nat × String) := builtinSymbols
  next : Nat := 519
abbrev Front := StateT SymbolTable Result

def intern (name : String) : Front Nat := do
  let st ← get
  match st.records.find? (fun p => p.2 == name) with
  | some (offset,_) => return offset
  | none =>
    if name == "." then throw (.unsupported "dotted syntax is unsupported")
    set {st with records := st.records ++ [(st.next,name)],next := st.next+name.toUTF8.size+1}
    return st.next

def parseDatum : Nat → Sexp → Front Datum
  | 0, _ => throw (.capacity "datum nesting exceeded")
  | _+1, .atom name => return .atom (← intern name)
  | fuel+1, .list items => do
    let ds ← items.mapM (parseDatum fuel)
    return ds.foldr Datum.cons (.atom 0)

def parseExpr : Nat → Sexp → Front Expr
  | 0, _ => throw (.capacity "expression nesting exceeded")
  | _+1, .atom "NIL" => return .nil
  | _+1, .atom name => return .variable (← intern name)
  | _+1, .list [] => return .nil
  | fuel+1, .list (.atom name::args) => do
    match name,args with
    | "QUOTE",[value] => return .quote (← parseDatum fuel value)
    | "QUOTE",_ => throw (.invalid "QUOTE expects one datum")
    | "COND",clauses =>
      let clauses ← clauses.mapM fun clause => do
        match clause with
        | .list [test,body] => return (← parseExpr fuel test, ← parseExpr fuel body)
        | _ => throw (.invalid "each COND clause needs a test and body")
      return .conditional clauses
    | "READ",_ | "PRINT",_ | "LAMBDA",_ =>
      throw (.unsupported s!"{name} is outside the first compiler's executable subset")
    | _,_ =>
      let values ← args.mapM (parseExpr fuel)
      let op := match name with
        | "CAR" => some Primitive.car | "CDR" => some .cdr
        | "CONS" => some .cons | "ATOM" => some .atom | "EQ" => some .eq
        | _ => none
      match op with
      | some op => return .primitive op values
      | none => return .call (← intern name) values
  | _+1, .list (_::_) => throw (.unsupported "computed function positions are unsupported")

/-- PROGRAM is a compiler input container, not a new Sector Lisp special form.
    Functions become quoted lambda data in the initial dynamic environment. -/
def lower (input : Sexp) : Front Program := do
  let (definitions,body) ← match input with
    | .list [.atom "PROGRAM",.list functions,body] => pure (functions,body)
    | _ => pure ([],input)
  let functions ← definitions.mapM fun definition => do
    match definition with
    | .list [.atom name,.list parameters,body] =>
      let symbol ← intern name
      let parameters ← parameters.mapM fun parameter => do
        match parameter with
        | .atom name => intern name
        | _ => throw (.invalid "parameters must be symbols")
      return Function.mk symbol parameters (← parseExpr 2048 body)
    | _ => throw (.invalid "function definition must be (NAME (PARAMETERS...) BODY)")
  let body ← parseExpr 2048 body
  return {functions,body,symbols := (← get).records}

def parse (text : String) : Result Program := do
  let tokens ← tokenize text
  let (input,rest) ← parseOne (tokens.length+1) tokens
  if !rest.isEmpty then throw (.invalid "expected a single input expression")
  return (← (lower input).run {}).1

end SlispCompiler
