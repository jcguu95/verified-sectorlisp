# GC machine-to-Lisp boundary

The fixed binary's relocation continuation starts at offset 455. Its actual
instructions are MOV DI,DX (455), ADD DL,DL (457), SUB CX,SI (459), CMP AL,0
(461), REP MOVSB (463), MOV CX,DI (465), POP DX (467), and RET (468). The
partition bytes at 457 and 461 are executed as byte arithmetic, including their
defined flags. The decoder also recognizes the other REP MOVSB site at 219.

`Core` uses the shared `State`, `ForwardBytes`, and `ByteAlu` models.
`RepMove` connects the REP data action to instruction fetch and execution,
derives its writes and register changes, and reconstructs both saved stack
words from a real memory frame. `GcMoveSetup` derives the byte count from the
scratch frontier and connects all eight actual instructions to the compacted
`MachineHeap` and the caller return.

`GcLispBoundary` connects successful car-first logical copying to `LogicalGc`
and its heap-aware `C.HeapCollect` relation. This reuse concerns the pure heap
collection relation; it does not assert that the assembly evaluator matches
all rules of the C evaluator. The boundary retains the exact compacted heap
and root identities, and separately proves that the root represents the same
Lisp `Value`. Initial logical allocation order and the copier execution derive
the output heap order and old-region closure; those output facts are not
assumed. The full recursive machine proof must still establish the successful
copier run and the staged entry state used by this continuation.

The instruction and boundary additions are source drafts awaiting remote host Lean
checks. Older immutable receipts certify their historical source/import
snapshots, not these changed definitions. The new Core and its complete
transitive dependents require fresh checks; all thirteen reused logical
inputs to the recursive GC chain also require clean committed-input receipts.
No Lean execution is performed on the Mac.

This REP model describes uninterrupted execution. Forward copying requires
DF=false, DS=ES=0x7c0, and explicit sixteen-bit offset bounds. The source does
not set DF with CLD, so DF=false must come from the stated entry/environment
conditions. Stack bounds protect the actual return words; recursive memory
frames also protect interned symbol bytes below the stack floor. These
conditions remain obligations for the full GC and evaluator theorem.
