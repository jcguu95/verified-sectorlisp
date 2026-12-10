import SlispCompiler.Wasm.Frontend

namespace SlispCompiler.Wasm
open SectorLisp

def byteEscape (byte : Nat) : String :=
  let digits := "0123456789abcdef".toList.toArray
  "\\" ++ String.singleton digits[(byte/16)%16]! ++ String.singleton digits[byte%16]!

def bytesLiteral (bytes : List Nat) : String := String.join (bytes.map byteEscape)

def dataSegment (offset : Nat) (bytes : List Nat) : String :=
  s!"(data (i32.const {offset}) \"" ++ bytesLiteral bytes ++ "\")\n"

def word32 (word : Nat) : List Nat := (List.range 4).map fun i => word/(256^i)%256

/-- Each original heap cell is a compiled expression entry. Guarding both
    fields keeps external mutations and dynamic source headers observable. -/
def compileNode (index : Nat) (cell : Cell) : String := Id.run do
  let (head,tail) := cell
  let p := 32768+4*index
  let h := pointerWord head
  let t := pointerWord tail
  let start := s!"(func $node_{index} (param $env i32) (result i32)
  (if (i32.or (i32.ne (call $car (i32.const {p})) (i32.const {h}))
              (i32.ne (call $cdr (i32.const {p})) (i32.const {t}))) (then
    (return (call $eval_dynamic (i32.const {p}) (local.get $env)))))
  (global.set $static_hits (i32.add (global.get $static_hits) (i32.const 1)))
"
  let body := if h == 12 then
      s!"  (call $hit (i32.const 2)) (call $car (i32.const {t})))\n"
    else if h == 18 then
      s!"  (call $hit (i32.const 3)) (call $evcon (i32.const {t}) (local.get $env)))\n"
    else s!"  (call $application (i32.const {h}) (i32.const {t}) (local.get $env)))\n"
  return start++body

def mutableGlobal (name : String) (value : Nat) : String :=
  "(global $"++name++" (export \""++name++"\") (mut i32) (i32.const "++toString value++"))\n"

/-- Generate Wasm text from a materialized source and explicit runtime text.
    A standard engine encodes/validates this text; the source language lowering
    and every specialized expression entry are generated in Lean. -/
def compile (source : SourceImage) (runtime : String) : String := Id.run do
  let count := source.heap.size
  let pages := max 1 ((65536+8*count+65535)/65536)
  let mut text := "(module\n" ++
    "(type $node_type (func (param i32) (result i32)))\n" ++
    "(import \"sectorlisp\" \"read_key\" (func $read_key_host (result i32)))\n" ++
    "(import \"sectorlisp\" \"write_byte\" (func $write_byte (param i32)))\n" ++
    "(import \"sectorlisp\" \"event\" (func $event (param i32 i32 i32 i32)))\n" ++
    "(import \"sectorlisp\" \"hit\" (func $hit (param i32)))\n" ++
    "(import \"sectorlisp\" \"abort\" (func $abort (param i32 i32)))\n" ++
    s!"(memory (export \"memory\") {pages} 2048)\n" ++
    s!"(global $initial_count i32 (i32.const {count}))\n" ++
    mutableGlobal "heap_count" count ++ mutableGlobal "finish" source.symbols.next ++
    mutableGlobal "fuel" 1000000 ++ mutableGlobal "steps" 0 ++
    mutableGlobal "heap_limit" 1000000 ++ mutableGlobal "atom_limit" 32768 ++
    mutableGlobal "cache" 0 ++ mutableGlobal "pending" 0 ++ mutableGlobal "scratch" 0 ++
    mutableGlobal "static_hits" 0 ++ mutableGlobal "dynamic_hits" 0 ++
    s!"(table {count} funcref)\n"
  if count > 0 then
    text := text ++ "(elem (i32.const 0) " ++
      String.intercalate " " ((List.range count).map fun index => s!"$node_{index}") ++ ")\n"
  text := text ++ dataSegment 0 (source.atoms.toList.take source.symbols.next)
  text := text ++ dataSegment 32768 ([0,4,12,18,23,28,34,38,42,47,50,471].flatMap word32)
  text := text ++ dataSegment 65536 (source.heap.toList.flatMap fun (p,q) =>
    word32 (pointerWord p) ++ word32 (pointerWord q))
  text := text ++ runtime ++ "\n"
  for (cell,index) in source.heap.toList.zipIdx do text := text ++ compileNode index cell
  text := text ++ s!"(func (export \"run\") (result i32)
  (global.set $scratch (i32.add (i32.const 65536) (i32.mul (i32.const 8)
    (if (result i32) (i32.gt_u (global.get $heap_limit) (global.get $initial_count))
      (then (global.get $heap_limit)) (else (global.get $initial_count))))))
  (call $eval (i32.const {pointerWord source.root}) (i32.const 0)))\n)\n"
  return text

end SlispCompiler.Wasm
