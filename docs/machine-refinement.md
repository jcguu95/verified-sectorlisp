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

## Fixed-byte and core instruction checkpoint

The remote host build `machine-build-r1-v1` produced the unchanged partition-enabled
512-byte image, SHA-256
`0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953`.
The committed image is `machine/sectorlisp.bin`. GNU binutils 2.35.2-72.el9
commands and executable hashes, source/linker hashes, symbols and conservative
entry decoding are recorded in `machine/build-manifest.json` and the remote host log.
The build receipt binds its output log; that log binds the archive/hash because
Python jobs do not have a compiler-artifact field. The pulled archive is checked
against that logged SHA and retained in `.lake/checkpoints/machine-build/`.

`X86/Binary` contains the exact byte list and checks its size, byte range, boot
prefix/signature and actual Cons/GC/Eval/Assoc/Cdr slices. `X86/State` defines
16-bit registers/segments, 20-bit physical addresses, byte memory, little-endian
word transfers and flags. `X86/Core` supplies ModR/M register/effective-address
decoding and actions for register XCHG, word MOV, LEA, register PUSH/POP,
relative CALL and RET. It checks the six actual Cons instructions at offsets
240, 242, 244, 246, 249 and 250, and their currently modeled actions preserve
flags. Original-8086 PUSH SP's decremented-value behavior is explicit.

This is a partial instruction model. Memory PUSH, byte operations, arithmetic
and its flags, branches, strings/REP, segment transfers, far jump and interrupts
still need their own semantics. Architectural specification review and the full Lisp representation theorem
remain open. The conditional Cons checkpoint below establishes loaded-code
preservation and execution under explicit word-boundary/resource conditions.
A decoder certificate alone does not
establish procedure correctness or real hardware correctness.

`machine-bytes-r1-v1`, `machine-state-r1-v1`, `machine-core-r1-v1` and
`machine-core-audit-r1-v1` all passed on remote host. Their four logs contain 44
declaration dependency records: only standard `propext` is used; the byte
facts and flag-preservation definitions have no axiom dependencies. Immutable
artifacts and a source bundle at audit input commit
`1cf969daccabe82853932ef638549b17ad8590d8` are bound by
`evidence/machine-core-artifact-archive.json`. Receipts, logs, source/import
snapshots, scoped verification and milestone hashes are saved in
`evidence/machine-core-*`. The report explicitly leaves full instruction,
Cons/GC/evaluator and environment verification false.

## Conditional machine Cons checkpoint

`X86/Memory` proves exact little-endian write/read and byte/word frame lemmas,
including distinct consecutive 20-bit bus addresses. `X86/LoadedCode` relates
CS memory to the fixed 512-byte image and derives fetched instruction windows,
step composition and flags preservation. `X86/Cons` follows the six actual
instructions from IP 240 through RET. Later code bytes are proved preserved by
the actual stores, rather than assumed independently at each step.

The input contract fixes CS=DS=SS=0x7c0 and BX=2, requires the initial binary
bytes loaded, 0x8000 <= CX, CX+4 < 0x10000, 512 <= SP and SP+1 < 0x8000.
All inequalities are natural-number offset inequalities. They imply code,
return-word and output-field separation and exclude frontier/address wrap for
this procedure. The strictly representable next frontier excludes allocating
through CX=0xfffc. The theorem does not assume allocation safety as its own
precondition: `cons_space_of_layout` derives the required byte inequalities.

`cons_machine` proves six CPU steps, preserved code, a four-byte cell at the
old CX with car=old DI and cdr=old AX, AX=old CX, CX increased by four without
wrap, SP increased by two, the original stack return IP and unchanged flags.
`cons6_regs` gives every register value; `cons_frame` preserves each memory byte
outside the four written bytes. These are atomic steps in the modeled CPU;
architectural specification review and asynchronous environment transitions
are still separate obligations.

`MachineCell` relates actual bytes to two encoded words. It does not yet relate
those words and the complete heap to `SectorLisp.Ptr`/Lisp values. This checkpoint
does not prove GC, evaluator, symbol/I/O/BIOS correctness or full binary
correctness. The next bridge connects the existing heap semantics to upward
four-byte pointers, then proves the unsigned GC branch and recursive machine
path. `X86/ConsAudit` audits the complete current instruction/Cons dependency
closure; `scripts/verify-machine-cons-evidence.py` checks its receipts, logs,
artifacts, source bundle and stated scope without executing Lean locally.

The accepted new jobs are `machine-memory-r1-v2`, `machine-loaded-code-r1-v3`,
`machine-cons-r1-v2` and `machine-cons-audit-r1-v1`. Their four logs contain 92
declaration dependency records, using only `propext` and `Quot.sound`. The audit
input commit is `abf097f6fde3803b5403c0eeb88a6d92a1314c4b`. Seven immutable
artifacts, including the instruction imports, and its source bundle are bound
by `evidence/machine-cons-artifact-archive.json`. Source/import snapshots, scoped
verification and the full evidence report are retained in `evidence/machine-cons-*`.
All 60 selected successful Lean jobs pass source/artifact/log verification.
Failed development attempts are retained and excluded from accepted proofs.

## Lisp heap representation checkpoint

`X86/HeapRep` uses the existing `SectorLisp.Ptr`, `Heap`, `write` and
`Represents`, with atom offsets below 0x8000 and cell index a encoded as
0x8000+4*a. `MachineHeap` relates every allocated cell's byte fields, the actual
CX frontier, bounded child pointers and heap domain. It preserves cell identity
and sharing; symbol-string validity and unallocated bytes remain separate.

`cons_machineHeap` derives the representation of `write h next (p,q)` at the
new frontier from the real Cons stores, proving all old field words unchanged.
`cons_refines_lisp` combines actual loaded-code execution with that heap
extension, encoded returned pointer, original return IP and the existing tree
representation proof. `encodePtr_injective` proves raw EQ identity preservation.
`gc_unsigned_test` relates unsigned encoded-pointer comparison to Lisp atom/old
cell classification; execution of CMP/JB and recursive GC remains open.

The accepted jobs `machine-heap-rep-r1-v2` and
`machine-heap-rep-audit-r1-v1` contain 85 axiom dependency records, using only
the allowed standard axioms. The audit input commit is
`131e640e96a9a71fbade162d9e9460b3cff56f04`. Nine immutable artifacts, including
the reused GC module and instruction/Cons imports, and its source bundle are
bound by `evidence/machine-heap-artifact-archive.json`. Check with
`python3 scripts/verify-machine-heap-evidence.py`. The GC/evaluator, symbol/I/O,
BIOS and architecture audit scope remain incomplete.

An Intel October 1979 8086 Family Users Manual scan (9800722-03) is retained
under `.lake/references/intel8086/`, with URL and hashes in
`evidence/intel-8086-manual.json`. Selected address, transfer, comparison and
conditional-jump pages were visually checked against the embedded OCR.
This reference review is not a complete architecture audit or a hardware proof.

## GC instruction and stopping-path checkpoint

The same CPU decoder and step now include the actual GC body's word CMP,
unsigned conditional branches, memory PUSH and ADD/SUB. Arithmetic explicitly
updates CF/PF/AF/ZF/SF/OF and preserves DF/IF/TF. Flag-preservation lemmas now
require a preserving instruction; Cons proves its unchanged flags directly.
No unconditional flags claim remains for the extended instruction set.

`gc_old_refines_lisp` derives the CMP/JB decision from `gc_unsigned_test`,
then follows four instructions fetched from the fixed loaded binary:
CMP DI,DX at 304, JB at 306, XCHG AX,DI at 249 and RET at 250.
For a bounded atom or cell below the mark, it returns the encoded original
pointer, preserves the complete heap and memory and reads the original return
word. Its explicit CS/SS and stack contract derives offset and physical
return-word bounds. It does not assume the desired GC postcondition.

Six accepted jobs recheck Core, LoadedCode, Cons and HeapRep and check Gc and
GcAudit. Their logs contain 175 declaration dependency records, including the
101-record aggregate audit, with only propext, Classical.choice and Quot.sound.
The audit input is `733f8b9a2270b54b7e39724eaa41076d94f4229d`.
Ten immutable imported/checked artifacts and that source bundle are bound by
`evidence/machine-gc-artifact-archive.json`. Artifact names include job IDs to
avoid the GC.olean/X86/Gc.olean collision on case-insensitive filesystems.
Run `python3 scripts/verify-machine-gc-evidence.py`; the global verifier checks
68 selected successful Lean jobs. Failed stopping-path proof elaboration
attempts v1/v2 remain recorded and are excluded from accepted proofs.

Earlier machine audits are checked against their archived source commits and
artifacts; the current GC audit is checked against current source hashes.
Recursive copying, staged pointer representation, forward REP MOVSB compaction,
whole-GC resources, the actual evaluator and symbol/I/O/BIOS conditions remain
open. Architectural review is still incomplete. This is a stopping-path theorem
in the modeled CPU, not a proof of the complete binary or real hardware.

## Staged heap and machine stack checkpoint

`X86/GcStaging` distinguishes original source fields below the scratch base from
new scratch fields above it: source pointers stay unadjusted, while scratch
children already encode their eventual compacted addresses. Initialization
follows from `MachineHeap`; `cons_stagedHeap` proves the real Cons stores preserve
this relation and all prior fields. The actual SUB AX,SI / ADD AX,DX / RET tail
at 324/326/328 executes three fetched steps, computes the logical renumbered
pointer with sixteen-bit arithmetic and preserves the staged heap. Stopping
calls preserve this relation too. Its 18 dependency records passed remote host in
`machine-gc-staging-r1-v2`; 22 source-bound imported artifacts and the input
bundle at `419f9ec33c81807697e93a2b4cd49d8ed53e7384` are archived.

`X86/GcStack` derives code and heap word separation from boot CS/SS/DS,
512 <= stack-store offset and offset+1 < 0x8000. Stack writes change memory,
but preserve original and preadjusted heap fields. It proves exact stack-word
readback, caller byte preservation above a store, and SP decrement without wrap
from 512+d <= SP. Actual `execute` PUSH and CALL preserve both `StagedHeap` and
loaded code, including the PUSH SP special case and CALL's saved next IP.
Its 17 dependency records (including one reused address lemma) passed remote host in
`machine-gc-stack-r1-v2`; 23 artifacts and input bundle
`c24b515cf0dc7b0143a05d9f65a51e996476a019` are archived.

Check the two phases without local Lean:
`python3 scripts/verify-machine-gc-staging-evidence.py` and
`python3 scripts/verify-machine-gc-staging-evidence.py machine-gc-stack`.
Both use only the allowed standard axioms; failed v1 development checks remain
recorded. Recursive call composition, complete caller stack frames, forward
byte compaction and whole-GC resource bounds remain open. These lemmas do not
establish the complete GC or evaluator refinement.
