import SectorLisp.X86.State
import SectorLisp.GC

namespace SlispCompiler
open SectorLisp

instance : BEq Ptr := ⟨fun p q => decide (p = q)⟩

/- Symbols are byte offsets in the atom table, never numeric Lisp values. -/
inductive Datum where
  | atom : Nat → Datum
  | cons : Datum → Datum → Datum
  deriving Repr, BEq

inductive Primitive where
  | car | cdr | cons | atom | eq
  deriving Repr, BEq

def Primitive.tag : Primitive → Nat
  | .car => 34 | .cdr => 38 | .cons => 42 | .atom => 50 | .eq => 47

def Primitive.arity : Primitive → Nat
  | .cons | .eq => 2 | _ => 1

inductive Expr where
  | nil
  | variable : Nat → Expr
  | quote : Datum → Expr
  | primitive : Primitive → List Expr → Expr
  | conditional : List (Expr × Expr) → Expr
  | call : Nat → List Expr → Expr
  deriving Repr

structure Function where
  name : Nat
  parameters : List Nat
  body : Expr
  deriving Repr

structure Program where
  functions : List Function
  body : Expr
  /-- Complete table, including the fixed builtin names. -/
  symbols : List (Nat × String)
  deriving Repr

structure Layout where
  segment : Nat := 0x7c0
  codeStart : Nat := 0x1000
  codeLimit : Nat := 0x4000
  stackBottom : Nat := 0x4000
  stackTop : Nat := 0x8000
  heapStart : Nat := 0x8000
  heapLimit : Nat := 0xfffc
  symbolLimit : Nat := 0x1000
  deriving Repr

inductive CompileError where
  | invalid : String → CompileError
  | unsupported : String → CompileError
  | capacity : String → CompileError
  | unknownLabel : Nat → CompileError
  deriving Repr

abbrev Result := Except CompileError

structure Image where
  layout : Layout
  /-- Zero selects the layout's data segment (initial compiler ABI). -/
  codeSegment : Nat := 0
  /-- Additional code-segment writes, separate from atom-name data. -/
  runtimeCode : List (Nat × X86.Byte) := []
  fullAssembly : Bool := false
  symbolError : Option Nat := none
  entry : Nat
  exit : Nat
  heapError : Nat
  unboundError : Nat
  typeError : Nat
  unmatchedError : Nat
  stackError : Nat
  code : List X86.Byte
  /-- Segment-relative byte writes; constants use the existing four-byte cells. -/
  dataBytes : List (Nat × X86.Byte)
  initialHeap : Array Cell
  initialEnvironment : Ptr
  sourceRoot : Ptr
  labels : List (Nat × Nat)
  symbols : List (Nat × String)

def Image.executionSegment (image : Image) : Nat :=
  if image.codeSegment == 0 then image.layout.segment else image.codeSegment

def pointerWord : Ptr → Nat
  | .atom s => s
  | .cell a => 0x8000 + 4*a

def wordBytes (n : Nat) : List Nat := [n % 256, n / 256 % 256]

end SlispCompiler
