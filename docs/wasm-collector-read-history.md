# Actual collector-read prefixes

H07/M5 remains open. Two modules add 16 audited entries for actual local reads,
the same three parent records leading to invoke16, and the full post-save
application marker's initial shape. The marker's preservation through the entire
saved suffix and its association with the specified collector still need proof.

## Actual reads and parent records

[CollectorLocalRead](../wasm-interpreter-proof/SectorLispWasm/CollectorLocalRead.lean)
adds 10 audited entries. Every actual getLocal reduction at a specified index
supplies a successful lookup as a conclusion and preserves its store/frame and
exact suffix. Constants before the read are retained, including the local3 value
before the application's local5 read. The proof inverts real reductions and
label contexts; it does not assume that the local slot exists or construct an
alternative successful execution. Every actual browser step at these opcodes
is the exact internal read.

[CollectorReadHistory](../wasm-interpreter-proof/SectorLispWasm/CollectorReadHistory.lean)
adds six audited entries. Its three-step theorem starts from the explicit actual
read3 configuration and a supplied ProjectedRun whose record list has at least
three records. It derives both lookup values, preserves those same read3/read5/
call-resolution parent projections, and splits the actual projected prefix from
the remaining run. The initialized instance supplies call16's actual mapping.
`local_read_leaf` composes each parent projection down to its exact local-read
source/result slice, including preceding constants and passive instructions.

These starting-configuration and record-list premises are explicit prerequisite
scope. The theorem does not yet derive that start from every saved application
suffix or show that the remaining run stops at the same observed collector.
Those are required before accepting M5.

## The whole saved suffix

The actual [application WAT](../sLispCompiler/browser-interpreter/interpreter.wat)
lines 197–203 saves heap_count before Evlis and Apply and ends with getLocal3,
getLocal5 and call16. `saved_marker_shape` proves that the actual post-save
configuration supplied by [M4](wasm-recorded-application-save.md) has its entire
Evlis/Apply prefix followed by that exact final marker. The prefix is direct-
call16-free; its only direct calls are Evlis17 and Apply19.

This is the base of the remaining marker invariant. Its preservation must cover
actual Core and typed-host transitions, separate child scopes, and both
memory.grow alternatives. It must derive marker-read parent records in the same
original journal and combine their values with M4's saved local3 and the same
owned invocation slice. Numerical bounds and nested mark order remain separate.

## Verification and original scope

Both modules, current root and the public
[CollectorReadHistory audit](../wasm-interpreter-proof/Audit/CollectorReadHistory.lean)
with 16 entries pass strict official Lean 4.36.0 on OD. The earlier 21+11+110
public entries are checked against that integrated root as well. These targets
have no warnings, errors or sorry and use only propext/Classical.choice/Quot.sound.
Exact source/output hashes and failed/successful receipts are retained privately.

Qualified successor uniqueness is used only at the nongrow/nontrap local reads
and call resolution. No prior child-success or memory.grow determinism premise
is added. The actual read supplies local presence; no initial slot/value or
numerical seed bound is assumed. The starting configuration and at least three
actual records remain explicit premises of the prefix theorem above.

M1–M4 stay verified; M5–M7, H07 and all 33 original leaves remain open. Original
unbounded initial_count, frozen READ/ReadFields, older metadata/raw PRINT aliases,
all 18 source cases and all allowed mixed-GC/success/failure/host outcomes remain
in the active native Goal. Source support, formal verification, branch delivery
and upstream acceptance are recorded separately. Personal GitHub CI stays disabled.

This work was aided by Muse Spark and Codex.
