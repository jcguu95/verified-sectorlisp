import SlispCompiler.Types

namespace SlispCompiler.Source
open SectorLisp

/- Executable pure assembly-profile reference. This is a test oracle, not a
   theorem connecting an executable function to AssemblyConcrete.Eval. The
   allocation, saved-tail, reread and car-first rules follow that relation.
   Atomic field reads and BIOS effects are outside this supported subset. -/
structure State where
  heap : Array Cell

abbrev Run := Except String

def fetch (st : State) : Ptr → Run Cell
  | .cell a => match st.heap[a]? with
    | some pair => .ok pair
    | none => .error "invalid heap pointer"
  | .atom _ => .error "atomic field reads are outside the supported subset"

def allocate (st : State) (p q : Ptr) : State × Ptr :=
  (⟨st.heap.push (p,q)⟩,.cell st.heap.size)

def assoc : Nat → State → Ptr → Ptr → Run Ptr
  | 0, _, _, _ => .error "association fuel exhausted"
  | fuel+1, st, name, env => do
    if env == .atom 0 then throw "unbound variable"
    let (pair,tail) ← fetch st env
    let (key,value) ← fetch st pair
    if key == name then return value
    assoc fuel st name tail

/-- Scratch cells contain their final relocated child pointers, as in the
    actual Gc routine. Source cells are read from the pre-copy snapshot. -/
def copy : Nat → Array Cell → Nat → Nat → State → Ptr → Run (State × Ptr)
  | 0, _, _, _, _, _ => .error "GC depth exhausted"
  | _+1, _, _, _, st, .atom s => .ok (st,.atom s)
  | fuel+1, source, mark, base, st, .cell a => do
    if a < mark then return (st,.cell a)
    let some (p,q) := source[a]? | throw "GC invalid source pointer"
    let (st,p) ← copy fuel source mark base st p
    let (st,q) ← copy fuel source mark base st q
    let index := st.heap.size
    let (st,_) := allocate st p q
    return (st,.cell (mark+(index-base)))

def collect (fuel mark : Nat) (st : State) (root : Ptr) : Run (State × Ptr) := do
  let base := st.heap.size
  let (copied,root) ← copy fuel st.heap mark base st root
  return (⟨st.heap.extract 0 mark ++ copied.heap.extract base copied.heap.size⟩,root)

def pairlis : Nat → State → Ptr → Ptr → Ptr → Run (State × Ptr)
  | 0, _, _, _, _ => .error "parameter binding fuel exhausted"
  | fuel+1, st, parameters, values, env => do
    if parameters == .atom 0 then return (st,env)
    let (name,parameters) ← fetch st parameters
    let (value,values) ← fetch st values
    let (st,pair) := allocate st name value
    let (st,env) := allocate st pair env
    pairlis fuel st parameters values env

mutual
  def eval : Nat → State → Ptr → Ptr → Run (State × Ptr)
    | 0, _, _, _ => .error "source evaluation fuel exhausted"
    | _+1, st, .atom 0, _ => .ok (st,.atom 0)
    | fuel+1, st, .atom s, env => do return (st,← assoc fuel st (.atom s) env)
    | fuel+1, st, code@(.cell _), env => do
      let (fn,args) ← fetch st code
      if fn == .atom 12 then return (st,(← fetch st args).1)
      if fn == .atom 18 then return ← evcon fuel st args env
      let mark := st.heap.size
      let (st,values) ← evlis fuel st args env
      let (st,result) ← apply fuel st fn values env
      collect (fuel+1) mark st result

  def evlis : Nat → State → Ptr → Ptr → Run (State × Ptr)
    | 0, _, _, _ => .error "argument evaluation fuel exhausted"
    | _+1, st, .atom 0, _ => .ok (st,.atom 0)
    | fuel+1, st, args, env => do
      let (expr,savedTail) ← fetch st args
      let (st,value) ← eval fuel st expr env
      let (st,values) ← evlis fuel st savedTail env
      return allocate st value values

  def evcon : Nat → State → Ptr → Ptr → Run (State × Ptr)
    | 0, _, _, _ => .error "conditional evaluation fuel exhausted"
    | fuel+1, st, clauses, env => do
      if clauses == .atom 0 then throw "no COND clause selected"
      let (clause,_) ← fetch st clauses
      let (test,_) ← fetch st clause
      let (st,predicate) ← eval fuel st test env
      let (currentClause,currentTail) ← fetch st clauses
      if predicate == .atom 0 then evcon fuel st currentTail env
      else
        let (_,bodyTail) ← fetch st currentClause
        let (body,_) ← fetch st bodyTail
        eval fuel st body env

  def apply : Nat → State → Ptr → Ptr → Ptr → Run (State × Ptr)
    | 0, _, _, _, _ => .error "application fuel exhausted"
    | fuel+1, st, .cell a, args, env => do
      let (_,functionTail) ← fetch st (.cell a)
      let (parameters,_) ← fetch st functionTail
      let (st,extended) ← pairlis fuel st parameters args env
      let (_,bodyTail) ← fetch st functionTail
      let (body,_) ← fetch st bodyTail
      eval fuel st body extended
    | fuel+1, st, .atom s, args, env => do
      if s > 50 then
        let fn ← assoc fuel st (.atom s) env
        return ← apply fuel st fn args env
      let (p,tail) ← fetch st args
      if s == 50 then return (st,match p with | .atom _ => .atom 4 | .cell _ => .atom 0)
      if s == 23 || s == 28 then throw "BIOS primitives are unsupported"
      if s == 34 then return (st,(← fetch st p).1)
      if s < 42 then return (st,(← fetch st p).2)
      let (q,_) ← fetch st tail
      if s == 42 then return allocate st p q
      return (st,if p == q then .atom 4 else .atom 0)
end

end SlispCompiler.Source
