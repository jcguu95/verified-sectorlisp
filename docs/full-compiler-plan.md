# Full compiler continuation design

This design is implemented and passed remote host job `full-build-r15`: 128 cases,
256 model checks, 128 independent x86 comparisons and five capacity cases.
Correctness proofs remain a later project. The full scope is the assembly
profile pinned by the supplied prover repository, not friendly-branch DEFINE
or Common Lisp features absent from Sector Lisp.

## Native blocks and dynamic code

Load a canonical S-expression into an explicit immutable initial source heap.
Compile each static cons node into a native evaluation block. A runtime dispatch
entry selects the block for a known initial pointer; newly constructed/read code
uses the existing evaluator. Calls from the evaluator back into static code use
those native blocks too. This supports dynamic function values, constructed
lambdas and metacircular programs without pretending new code was known at AOT
compile time. A runtime JIT can replace this fallback later if requested.

NIL and symbols retain the raw evaluator path. QUOTE reads its current argument
cell. COND uses the current clause list, preserving predicate effects and
post-predicate rereads. Applications preserve Evlis allocation order, function
snapshot, argument-tail snapshots, Pairlis ordering and car-first collection.
The existing runtime routines are machine code, not assumed source-result
transitions. Guard known block dispatch against changed node headers when the
chosen environment permits memory mutation.

## Separate code and data views

Intern scans the original runtime bytes as atom-name data. Patching those bytes
in DS would alter token interning or introduce an early empty record. Therefore
keep the original runtime bytes in DS and place the compiled runtime/dispatch
code in a separate CS segment. Keep DS/ES/SS and the pointer encoding compatible
with the existing heap model. BP remains the actual reader cache; the original
Cons, Gc and Assoc routines preserve it. BX remains 2 for original routines and
BIOS page/color semantics.

Code loading must validate physical address spans, not only equal offsets in
different segments. Relative relocations stay within the code segment. Stack
and heap guard constants live outside the usable heap suffix; guard operations
must not clobber BP, SI, DI, DX or AX. Source states and interpreter oracle retain
original code bytes and their own CS entry, without compiler patches.

## Tests and completion

Run the first compiler corpus, canonical lambda/function-value cases, numeric
symbols, dynamic lookup and shadowing, duplicate/extra parameters, dynamically
constructed code, and metacircular evaluation. Add exact READ/PRINT fixtures for
intern identity/frontier, lookahead/cache, echo, raw return values, and ordered
BIOS events. Execute INT/IRET data actions with a stated firmware profile.

Compare compiled and original byte execution in both the Lean model and an
independent x86 emulator. For valid pure source derivations compare raw result,
live heap and environment; for raw/effect cases compare actual words, event
sequence and the relevant state projections. Tests of source-only behavior or
valid-form rejection never count as native compiler support. Keep explicit
resource limits and distinguish divergence/fuel exhaustion from semantic error.

The full-language semantic matrix maps every declared rule family to executable
cases. This is not a claim that finitely many tests exhaust all possible programs
or prove compiler correctness. The output requires a real-mode loader; a boot
stub and an interactive REPL wrapper remain separate future entry modes.
