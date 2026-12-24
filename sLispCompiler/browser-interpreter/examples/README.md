# Examples

Choose an example in the demo, then press Run. All examples are embedded in the
single HTML file, with indentation; no network fetch is needed. Indentation and
newlines are ordinary whitespace. PROGRAM shorthand is enabled automatically in the browser.

- [Build a pair](cons.lisp): `(HELLO . WORLD)`.
- [Apply a function](lambda.lisp): `A`.
- [Choose a branch](cond.lisp): `YES`.
- [Read and print](read.lisp): enter `(A B) `; READ echoes and PRINT prints it.
- [GC and identity](gc.lisp): `NIL`, because the car-first collector duplicates
  shared newly allocated cells. This follows the original runtime behavior.
- [Recursive list copy](recursive.lisp): `(A (B C) D)`.
- [Metacircular evaluator](metacircular.lisp): a Lisp evaluator evaluates a
  quoted Lisp program that finds the first atom in `((A) B C)`, returning `A`.
  This is an adaptation of the classic McCarthy evaluator idea; compare the
  [original Sector Lisp challenge](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/lisp.lisp).
  It handles the five pure primitives, QUOTE, COND and function application;
  equivalence to the outer interpreter is *not established* by a proof.
- [Church numerals](church.lisp): `((T T T T T) (T T T T T T))`, showing `2 + 3`
  and `2 × 3`. A numeral applies STEP repeatedly to SEED. MARK builds a list
  of T, so the result makes the iteration count visible without native integer
  arithmetic. The numerals accept two arguments; the operations keep dynamic
  bindings active instead of returning lexical closures. STEP/SEED parameter
  names avoid capturing MUL's F binding.
- [Reverse a list](reverse.lisp): `(D C B A)`.
- [Symbolic differentiation](differentiate.lisp): `(PLUS (TIMES 1 X) (TIMES X 1))`
  for the derivative of `X × X`. It builds expression data using the sum and
  product rules. The constants `0` and `1` are symbols; there is no numeric
  arithmetic or algebraic simplification.
- [Flatten a tree](flatten.lisp): `(A B C D E)`.
- [Association-list lookup](lookup.lisp): `SECOND`.
- [Map over a list](map.lisp): `((A) (B) (C))`.
- [Filter a list](filter.lisp): `(A A)`.

Try replacing the final Church expression with `(ZERO MARK NIL)`,
`(SUCC THREE MARK NIL)`, `(ADD TWO THREE MARK NIL)`, or `(MUL TWO THREE MARK NIL)`.
Keep the definitions intact. The metacircular example's quoted program can also
be edited independently of the evaluator definitions.

These examples run inside the WASM interpreter. JavaScript supplies the browser
interface and displays the returned object. Finite tests are not correctness
proofs of either the WASM interpreter or the Lisp programs.

*Work aided by Muse Spark, Codex, Claude.*
