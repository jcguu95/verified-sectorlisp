# Fixed 8086 machine refinement

The active goal is to establish 8086 execution semantics, a Sector Lisp semantic
model and a representation relation, then prove the fixed binary's collector
and evaluator correct under explicit resource/environment conditions.

1. Build and pin the unchanged source at upstream commit
   `162c845c1dc3d0ac445951b6ef5af9f660682143`, with partition table enabled.
   Retain source/linker/build hashes, actual binary bytes, symbols, instruction
   entry decoding, successful remote host receipt and outputs. Building is not verification.
2. Define the 16-bit registers, segment/address calculation, byte memory, flags,
   stack and instruction decoding/steps used by those bytes. Model REP operations
   and interrupt/environment transitions explicitly. Instruction definitions
   need architectural justification; no shortcut GC/Eval semantic instruction.
3. Define the actual four-byte upward cons layout and its Lisp representation.
   Prove the machine Cons and GC paths and forward byte move, with wrap, overlap,
   stack, protected-code/symbol regions and caller preservation obligations.
4. Prove machine evaluator correspondence, accounting for assembly-specific
   COND tail branching, Evlis saved cdr, iterative Pairlis and binding precedence,
   direct NIL handling, atom builtin ordering, raw EQ, symbol strings and I/O.

The C interpreter's signed two-word pointers and checked abstract Run traces do
not certify this assembly. Existing tree/heap semantics and proofs may be reused
only where the representation and control-flow correspondence are established.
Conservative static disassembly is navigation evidence, not instruction/refinement
proof. Overlapping instructions, including Assoc/Cdr, need separate decoding.

All Lean calculations run only on remote host. Accepted proofs must have no sorry/admit
or added unproved axioms. Save source-bound receipts, artifact hashes, dependency
checks and commits; do not mark the goal complete from a build or partial bridge.
