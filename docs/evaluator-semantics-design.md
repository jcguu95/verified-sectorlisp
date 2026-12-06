# Remaining evaluator correspondence

This records remaining source and environment obligations. The checked
heap-aware and signed-word partial-correctness proofs are documented separately
in [word correspondence](word-evaluator.md) and [resources](evaluator-resources.md).
The upstream commit remains 162c845c1dc3d0ac445951b6ef5af9f660682143.

## Language state and observations

The language state must contain a heap, allocation frontier, expression pointer,
and dynamically scoped association-list environment. Values at the operational
boundary are atom/cell pointers. EQ compares those pointers, including cons
identity. `Value` trees describe a separate content observation. The proved
injective word encoding allows exact pointer equality to be related to signed
word equality; it must not be replaced by structural equality.

A logical collector relation must state the two recursive orders and fresh
writes as operations. The live-word collector must refine that relation with
the same allocation identities. Its final `compactHeap` restores the logical
heap used by the evaluator. A constructor must not assume its own semantic
preservation or the final representation/layout as a premise.

## Procedure correspondence

- Assoc traverses the current environment, comparing symbol representations.
- Evlis evaluates the head before recursively evaluating the tail. Its temporary
  head result and remaining source list survive the nested call's saved mark.
- Pairlis extends the current environment. The C nested Cons expression has
  a sequencing choice for allocating a binding versus building the remainder.
- Evcon evaluates tests and selects the first non-NIL result.
- Apply performs primitive dispatch, resolves named functions in the current
  environment, or evaluates an anonymous function body in the extended current
  environment. It does not create lexical closures.
- Eval handles symbols, QUOTE, COND and application, including the implementation's
  collection boundary. Every nested call must preserve older caller roots and
  return a live pointer in a valid heap. The existing heap/GC boundary theorems
  supply those operations. Mutual induction over the heap-aware and signed-word
  evaluator relations is now checked; compiled-source and binary lowering remain open.

Lisp programs may diverge. The target theorem must cover successful finite
executions with an explicit sufficient resource budget, and relate their traces
and results. A fuel-bounded interpreter's success or a semantic result must not
be smuggled into a claimed totality premise. Undefined primitive arguments and
malformed forms require an explicit domain or error specification.

## Separate target profiles to investigate

The assembly is not a compiled copy of lisp.c. The C Eval branch for COND
returns through its GC epilogue, while the assembly branches directly to Evcon
and tail-enters Eval for the selected expression. The assembly Pairlis prepends
bindings iteratively; the C Pairlis constructs its list recursively in the
parameter order. Duplicate parameter precedence therefore needs an explicit
semantic treatment. Assembly Eval returns NIL directly, while C Eval calls
Assoc for any nonnegative atom, including NIL. These source differences must be
resolved in the semantic profiles rather than assuming C behavior is already a
proof of binary behavior. No atom-only restriction on EQ is authorized by these
differences; cons identity remains part of the requested goal.

The binary's builtin string offsets/order and unsigned GC comparison differ
from the C symbol codes and negative-word allocation orientation. Exact bytes,
16-bit arithmetic, segments, flags and stack transitions must be checked.

## Symbols and I/O

The positive symbol table must distinguish legal interned-symbol starts from
arbitrary bounded integers, contain terminating strings, and remain separate
from live heap and protected code/stack regions. `AtomsFit32` only establishes
an integer bound; it does not establish any of these table facts.

READ must be connected to tokenization, list construction and interning under
finite input/table/heap capacity. PRINT must be connected to symbol and list
output, including the dotted-tail character and newline behavior. Peripheral
input/echo/output events need a declared trace interpretation.

For the 8086 target, BIOS keyboard/video service contracts, register/flag
preservation, initial direction flag, boot loading and writable stack/segment
conditions must be explicit. These contracts describe the external environment;
they may not replace proofs of the program's own parser, printer, collector or
evaluator. Actual machine stack accesses remain open despite the parameterized
recursive-frame budget already proved.
