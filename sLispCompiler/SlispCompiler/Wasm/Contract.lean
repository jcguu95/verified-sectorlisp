import SlispCompiler.Types

namespace SlispCompiler.Wasm

/-- Language observations shared by the source evaluator and Wasm runner.
    Addresses encode Lisp identity; they are not Wasm physical addresses. -/
structure Observation where
  result : Option Nat
  heap : List Nat
  atoms : List Nat
  readerCache : Nat
  remainingInput : List Nat
  output : List Nat
  events : List (List Nat)
  terminal : String
  deriving Repr, BEq

/-- A future target semantics can use this relation without depending on
    the existing engine or its physical memory layout. No theorem is claimed. -/
def Corresponds (source target : Observation) : Prop := source = target

def semanticRules : List String :=
  ["eval.nil", "eval.symbol", "eval.quote", "eval.cond", "eval.application",
   "evlis.nil", "evlis.cons", "evcon.selected", "evcon.skipped",
   "apply.anonymous", "apply.resolve", "apply.eq", "apply.cons", "apply.atom",
   "apply.car", "apply.cdr", "apply.read", "apply.print",
   "assoc.found", "assoc.skip", "pairlis.nil", "pairlis.cons",
   "gc.atom", "gc.old", "gc.copy", "scan.space", "scan.join", "scan.stop",
   "read.atom", "read.list", "read.close", "read.cons", "intern.existing",
   "intern.new", "print.atom", "print.proper", "print.cons", "print.dotted",
   "put.cr", "put.plain"]

def errors : List String :=
  ["unreachable runtime error", "evaluation fuel exhausted",
   "heap capacity exhausted", "atom storage exhausted", "invalid heap pointer",
   "atomic field outside supplied data", "unrepresentable raw word",
   "EOF during READ", "READ accepts ASCII input", "empty reader token",
   "unbound variable", "invalid association list", "invalid binding",
   "invalid parameter list", "insufficient argument list",
   "no COND clause selected", "invalid GC source pointer",
   "unterminated atom name", "Wasm linear memory capacity exhausted"]

end SlispCompiler.Wasm
