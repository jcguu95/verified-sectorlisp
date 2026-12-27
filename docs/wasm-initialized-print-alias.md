# Initialized PRINT alias: runtime evidence and original source witness

The unchanged shipped WASM interpreter reaches a heap frontier above9088 from
ordinary ASCII input, within its untouched default resource limits. A concrete
`ATOM` context returns `T`. Separately, Lean constructs the complete ORIGINAL
source READ from this exact initialized input, then an ORIGINAL evaluator branch
admitting `NIL` through its noncanonical PRINT result. A formal actual whole-program
machine execution and the required full source correspondence remain open.
A differing admitted source branch alone does not establish a counterexample to
every refinement direction. This is evidence against assuming alias exclusion
from default limits, not a completed formal initialized counterexample or a full
interpreter correctness theorem.

## Exact experiment

Use the existing authorized Node installation on an OD and a fresh output
directory. The runner refuses an existing directory and records progress before
parsing and evaluating; inspect receipts after interruption rather than replaying
an UNKNOWN job.

```sh
node scripts/verify-wasm-initialized-print-alias.js /absolute/fresh/output-directory
```

The runner uses the original `SectorLisp` constructor, `parse` and `evaluate`
methods, with no heap seeding, mutations, options overrides or new dependencies.
It compares every byte of the4603-byte shipped `interpreter.wasm` with the literal
array in `RepairedImage.lean`, and checks SHA256
`2fca2f930861acf87e53770812472554bfa756c199e4ef1effc7aa278ac35f37`.
The exercised `interpreter.js` SHA256 is
`9279ea89dc7ddda43cff7b0e0a72cec4ac7b7fadaf0de87e90d8bb349e9db6d6`.

The expression is `(ATOM (PRINT (QUOTE EQ)) (QUOTE TREE))`, where TREE is a
balanced binary tree of5000 `A` leaves. Both arguments are evaluated, even though
ATOM uses the first one. READ allocates the quoted tree before evaluation starts.
The runner also includes an8-leaf control. No quote shorthand is used.

The completed execution used Node v16.20.2. Defaults were fuel1000000,
heap limit1000000 and atom limit32768. For5000 leaves:

- Raw source length20031, normalized input length20032; consumed input20032.
- READ root72792, representing cell10006; frontier10007; name-record finish480;
  cache and pending both0; READ steps55057; remaining fuel944943.
- Cell9088 is allocated. The initialized ASCII EQ symbol is47; the raw bytes at
  legacy record offset6 are not EQ spelling.
- Evaluation takes20 additional steps, returns word4 (`T`), retains frontier10007
  and has fuel944923. Output bytes are `[69,81]`, with ordered teletype events
  `[["teletype",69,0,2],["teletype",81,0,2]]`; no remaining input keys.
- Raw source SHA256, without a trailing newline, is
  `207b01e8a04e54b4d729e6174e13df3e4daeca719b017122ab93a94aa8f06d3c`.

Full parsed heaps and host traces belong on the OD or persistent storage. The
portable runner's output-directory adaptation and added checks were syntax
checked and statically checked against the completed original runner artifacts;
that completed runtime experiment was not replayed.

## Kernel-checked source boundary

[RepairedPrintAliasContext](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasContext.lean)
constructs ORIGINAL NamedEvalCost and erases it to ORIGINAL AssemblyLisp.Eval.
It uses actual initialized EQ spelling at47, nine shell fields, fresh heap,
frontier above9088 and explicit printer metadata. PRINT admits cell9088 as its
return because it has the same encoded16-bit AX3584 as atom3584. The saved
frontier makes that cell old during GC. Outer ATOM then returns NIL, with exact
cost20 and two ordered events. No future Eval or collector execution is assumed.

[RepairedPrintAliasObservedShell](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasObservedShell.lean)
specializes this to the nine observed native READ cells at frontier10007 and
payload cell10001. Every other prefix cell remains an arbitrary background.
It uses original initialized name records plus the actual new `A` record at478
and the existing `RecordConcrete.carriedMetadata`; it does not strengthen or
canonicalize the original PRINT outcomes. The completed artifact audit checks
all nine fields and that every observed raw heap field decodes to an atom or
allocated cell.

[RepairedPrintAliasReadAssembly](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasReadAssembly.lean)
now constructs ORIGINAL ReadCost for the complete exact normalized input,
with rootcell10006, cost55057, frontier10007, records+A478/finish480 and empty
remaining keys. The proof composes the actual fixed ATOM/PRINT/QUOTE prefix with
[RepairedOriginalReadTree](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalReadTree.lean),
whose structural derivation covers every supported positive leaf count, including
all5000 leaves and arbitrary BIOS tails. Its name table is the result of a single
intern of A. Original heap-frame and validity theorems derive the nine shell fields
and freshness; they are not assumed post-READ observations. Frozen original atomic
fields stay frozen. Only the small fixed prefix is reduced computationally.

The same certificate reaches the actual parse boundary and the ORIGINAL NIL
branch at20 evaluator ticks and two ordered events. It does not replay the completed
WASM experiment or substitute corrected record-named READ for the original relation.
[Verify both entries](../audit.md#original-initialized-read-and-nil-branch).
[RepairedReadAtomicFrame](../wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicFrame.lean)
transports the reader-only cost derivation to an arbitrary fixed atomic-field map;
it does not equate original frozen Eval fields with the final raw view.
[RepairedOriginalInitializedNativeRead](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalInitializedNativeRead.lean)
now discharges every scalar READ resource/host duty under unchanged defaults and
constructs actual run36 warmup and native31 READ with exact host fuel/steps writes
and rule restoration. The full returned raw state has fuel944943/steps55057,
rootcell10006, frontier10007 and records+A478/finish480, preserving memory growth,
ordered parser effects and remaining input. It starts from the verified one-page
initialized store and retains explicit caller instance equality and host bindings.
No successor representation or future run is a premise.
[Verify entries](../audit.md#original-initialized-native-warmup-and-read).

[RepairedInitializedPrintAliasEval](../wasm-interpreter-proof/SectorLispWasm/RepairedInitializedPrintAliasEval.lean)
now constructs actual native22 Eval and its complete run36/native31/native22
composition with explicit host boundaries. The finite source certificate derives
every temporary allocation and stopped copy within peak10009/480, returns T at20
ticks, emits exactly EQ and restores the exact parsed heap. All scalar resource
and host duties follow under unchanged defaults. The full final raw state has
fuel944923/steps55077, retaining the actual names/frontier, memory growth and
ordered effects. Parser observations are kept separately from cleared evaluator
output. No post-READ heap, evaluator certificate or future machine run is assumed.
[Verify six entries](../audit.md#initialized-native-print-alias-evaluator).

This is the concrete initialized execution, not the full required original
correspondence. The original NIL alias remains admitted separately; its existence
alone does not reject every refinement direction.
The original metadata, mixed-GC, full success/failure and admitted host scope
remain unchanged and open.

Contribution aided by Muse Spark and Codex.
