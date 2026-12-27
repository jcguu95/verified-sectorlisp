# Actual application mark: verified prerequisites and remaining gates

H07 remains open. Three formal modules add17 public declarations and the strict
OD module/root/public110-entry audit passes. They establish the actual native20
frame, an actual finite hit/read/save prefix, and preservation of local3 in every
specified actual suffix from its saved configuration. The complete collector
history and numerical mark obligations below still need proof.

## H07 proof milestones

These seven milestones refine H07; they do not add seven original requirements
or change the original34-leaf register. Three are verified and four remain open.

- [x] M1: derive the actual native20 instance, six locals, result arity1 and exact application body from a concrete native entry.
- [x] M2: construct the actual hit4/getGlobal1/setLocal3 prefix from that entry and a successful actual global lookup, retaining its store/world and saved value.
- [x] M3: preserve that saved local3 value through every specified actual suffix starting at the post-save application configuration, including nested Evlis/Apply/GC and both memory.grow alternatives.
- [ ] M4: show that every specified actual caller20 run reaching the observed collect16 invocation necessarily passes this save point; retain the same chronological history.
- [ ] M5: extract the actual getLocal3/getLocal5 argument transitions at that same collect16 slice and identify its argument with the saved count.
- [ ] M6: derive nested active-mark order through Evlis/Apply/GC and their return contexts.
- [ ] M7: derive the required numerical mark bounds at every relevant actual prefix without adding a new seed restriction or assuming successful future execution.

## Source and semantic correspondence

The repository's actual [application WAT](../sLispCompiler/browser-interpreter/interpreter.wat)
lines197–203 saves count before Evlis and Apply, then passes local3 and local5 to
collect. Its exact Lean body is
`[const32 4, call3] ++ applicationSaveMark ++ applicationEvlisCall ++ applicationAfterEvlis`
in [RepairedApplicationControl](../wasm-interpreter-proof/SectorLispWasm/RepairedApplicationControl.lean).
`applicationSaveMark` is `[getGlobal1,setLocal3]`; the post-save tail writes
locals4/5 and calls Evlis17, Apply19 and collect16.

The pinned Iris-Wasm semantics is
`elefthei/iris-wasm-lean@cbda7a8c9fb39f89b1e3ddcff22400fde26fd1ad`, preserved in
the [owner fork](https://github.com/jcguu95/iris-wasm-lean). Its `Wasm/Opsem.lean`
native invocation rule derives locals from actual arguments plus `nZeros` of the
closure's local types. Its setLocal rule requires an existing slot; getGlobal
uses actual instance and store lookup. `teeLocal` expands into a real setLocal,
so the write predicate tracks both. Label contexts preserve the current scope;
a nested local instruction owns a separate frame. Both memory growth rules are
included in the reduction induction.

[HostExecution](../wasm-interpreter-proof/SectorLispWasm/HostExecution.lean) uses
typed LLfill resumption and retains the outer frame. The actual hit3 import
records rule4, preserves the store, and yields `hitWorld world 4`, as used by
[HostImports](../wasm-interpreter-proof/SectorLispWasm/HostImports.lean).

## Exact verified claims

[NativeLocalSlots](../wasm-interpreter-proof/SectorLispWasm/NativeLocalSlots.lean)
adds10 declarations. `reduce_free`/`browser_run_free` preserve absence of direct
local3 writes in the current native scope. `reduce_slot`/`browser_run_slot`
preserve that frame's optional local3 value. `application_tail_free` verifies
the exact post-save application tail; `application_tail_slot` applies the
invariant to every specified real suffix starting there. Globals and memory
are arbitrary; neither child success nor count/capacity bounds are hypotheses.

[ApplicationMarkOrigins](../wasm-interpreter-proof/SectorLispWasm/ApplicationMarkOrigins.lean)
adds2 declarations. `allocated_application` checks the actual address20 closure.
`entry_shape` derives its instance, frame length6, arity1 and exact body from
`StatefulFrameOrigins.NativeEntry`. It analyses the actual reduction and its
contexts; no argument-count or initial-frame-size assumption is added.

[ApplicationMarkSave](../wasm-interpreter-proof/SectorLispWasm/ApplicationMarkSave.lean)
adds5 declarations. `saved_slot` and `save_steps` prove the actual assignment and
getGlobal/setLocal transitions. `application_prefix` constructs the finite
hit/read/save run, with explicit actual frame/store lookups. `entry_prefix`
derives the instance, slot bound and body from the actual native20 entry, so its
only additional store premise is `store.globals[1]? = some global`.
`application_suffix` preserves `global.val` along every specified real suffix
from that saved configuration.

The prefix theorem is existential. The suffix theorem starts at its actual
saved configuration. Their conjunction does not yet show that an arbitrary
observed collector record belongs to that suffix. Missing global lookup cases
are not silently excluded from H07. The already verified
[collector origins](wasm-collect-invoke-origin.md) provide the same observed
caller20 entry, parent journal and invoke16 slice needed for M4/M5.

## Verification and scope

The existing official Lean4.36.0 toolchain and five fixed dependency pins are
unchanged. All17 declarations, the current root and public
`Audit/ExecutionOrigins.lean` with110 dependency entries pass strict OD checking:
no errors, warnings or sorry, and only propext/Classical.choice/Quot.sound.
Private failed drafts and successful receipts are retained; completed jobs are
not replayed. Formal integration checks use the exact verified source bytes.

H06 stays verified, H07 stays open, and33 original leaves remain open. The
original seed's unbounded initial_count, frozen READ/ReadFields distinction,
older metadata, raw PRINT aliases, all18 source cases and all allowed mixed-GC
outcomes remain in scope. Source support, Lean verification, public delivery and
upstream acceptance are separate. The native Goal remains active on
`proof/wasm-interpreter`; personal GitHub CI stays disabled.

This work was aided by Muse Spark and Codex.
