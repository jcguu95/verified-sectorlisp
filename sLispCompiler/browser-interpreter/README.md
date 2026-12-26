[Play the demo](https://jcguu95.github.io/verified-sectorlisp/) · [Project README](https://github.com/jcguu95/verified-sectorlisp#readme)

# Sector Lisp WASM interpreter

The current4603-byte runtime repairs original initial-name lookup after long READ. The fast twelve-name table remains; fallback scanning now starts at byte0, so non-ASCII pending bytes derived from the raw reader cache can resolve original instruction-byte names. `(CONS (READ NIL) (READ NIL))` with187 ASCII `A` characters and two spaces now returns the original atom55 as its second value.

[Repair, regression and Lean evidence](../../docs/verification-archive.md#historical-records). The whole current 4,603-byte module decoding, canonical initialization and source-certified runtime profiles are rebound to this repaired binary. Complete interpreter correctness remains open.

Work aided by Muse Spark and Codex.

Download [sectorlisp.html](sectorlisp.html) using GitHub’s **Download raw file**,
open it in a browser, and press **Run**. The file embeds the
WASM module and Worker; it needs no server, extension, Lean installation or
network connection. Each run starts a fresh interpreter. The new demo has passed Chrome rendering and interaction checks with the HTML
loaded in memory; The demo is deployed on GitHub Pages; Firefox behavior has not been separately verified.

The original [runtime-core.wat](../SlispCompiler/Wasm/runtime-core.wat) and
[runtime-io.wat](../SlispCompiler/Wasm/runtime-io.wat) were support code for our
Lean Sector Lisp → WASM compiler. The former contains generic Eval/Apply,
primitives, dynamic environments and car-first copying GC. The latter contains
READ, token scanning, symbol interning, keyboard echo and PRINT. Compiler output
previously specialized source expression entries and called this runtime.

This interpreter starts with an empty expression table. It exports the existing
WASM reader and evaluator: source text → WASM READ → heap expression → WASM Eval.
JavaScript validates source structure, supplies a separate ASCII stream for
program READ, displays results and controls a Worker. It does not evaluate Lisp.
Optional PROGRAM shorthand uses the compiler's existing lowering into ordinary
anonymous application and quoted function values. It is always enabled in the browser; no setting is required.

The seven primitives are ATOM, EQ, CAR, CDR, CONS, READ and PRINT. QUOTE, COND
and dynamic function application are supported. Symbols are case-sensitive;
numbers and apostrophes are ordinary symbols. READ needs a following delimiter.
PRINT retains the original raw return behavior; it does not necessarily return
the object printed. The result panel renders the returned value without calling
PRINT. Output bytes use CP437 for display.

A decorative Matrix-style Canvas background runs automatically. It pauses
when the page is hidden and slows down for reduced-motion preferences. The animation
runs in JavaScript; all Lisp evaluation remains in WASM.

To serve it to another computer on your LAN, see [LAN instructions](README-LAN.md).
The browser code and WASM binary are self-contained; Python is needed only for
the optional static server.

## Validation

Run on remote host with existing Python and Node; no additional dependency is needed:

```sh
python3 build.py
python3 test-corpus.py
python3 package.py
node test.js
node test-extra.js
node test-initial-names.js
node test-ui.js
node test-examples.js
```

- All 780 sealed cases pass through the generic runtime, with exact comparison
  of termination, result word, memory, GC, READ/PRINT, ordered events, remaining
  input, reader cache, resource frontier, steps and rule observations.
- All 733 cases without test-only raw header overrides or memory mutations pass
  through direct text input. Compare values, termination, program output,
  events and input consumption; parsing has its own allocation and fuel costs.
  These include the compiler's explicitly enabled PROGRAM shorthand.
- The other 47 cases are covered in the 780-case materialized suite; they need
  fixture-specific raw fields or memory mutations, rather than plain text.
- All 40 runtime rule families are covered.
- 24 additional host/resource/packaged Worker tests pass.
- 13 initial-name/raw-cache regressions pass, covering cache-byte wraparound and the packaged Worker.
- 19 UI logic tests pass, including all fourteen examples, errors, Stop, Reset and
  keyboard execution. These use a DOM shim and real Node Workers, and do not
  establish browser file/Worker policy compatibility. Separate headless Chrome
  checks verified four advanced examples, Canvas drawing.

54 example tests cover numerals zero through three, successor, addition and
multiplication, metacircular evaluation, tree/list operations and symbolic
differentiation. See [examples](examples/README.md).

The browser defaults to one million fuel units, 65,536 heap cells, a ten-second
Worker deadline and bounded source/input/output sizes. Stop terminates the
Worker. Engine recursion or memory traps are reported as errors.

A correctness proof of this WASM interpreter is *not established*. Existing
8086 proof results are separate and preserved. Passing finite tests does not
replace a proof of WASM semantics or interpreter correctness.

## Reproducible runtime reuse

The base module is the NIL program in the previously sealed compiler acceptance
archive (`../evidence/wasm-acceptance-01-artifacts.tar.gz`, SHA-256
`82716dd1fdad830b7fabeca38cd37b2946ca49c1e1c2203dab20d867e61ab49f`).
It has no specialized expression functions and an empty expression table.
`build.py` checks that both complete WAT runtime files occur in the archived WAT. It adds `read` and `evaluate` exports, removes the eight-byte source-incompatible native18 Evcon guard, and repairs native28's name-search fallback from offset 478 to offset zero. The current module is 4,603 bytes. Other instruction bodies, data, memory and table declarations are preserved. `interpreter.wat` records the corresponding source changes.

The sealed archive is historical input, retained outside tracked `evidence/` directories. Supply it explicitly after downloading or restoring it from the archive:

```sh
python3 build.py --archive /path/to/wasm-acceptance-01-artifacts.tar.gz
python3 test-corpus.py --archive /path/to/wasm-acceptance-01-artifacts.tar.gz
```

The committed SHA-256 pin for the redacted input archive is checked before use. The generated build receipt is written into ignored `evidence/`; proof rechecking does not require that receipt. See the [verification archive](../../docs/verification-archive.md).

Pinned repository source: `jcguu95/verified-sectorlisp` at
`45be75630e878fd16ff3ec7938252671a2100f0a`. Based on the original
[Sector Lisp](https://github.com/jart/sectorlisp) and its
[ABC garbage collector](https://justine.lol/sectorlisp2/).

*Work aided by Muse Spark, Codex, Claude.*


The current shipped module, formal repaired image and browser-embedded artifact have SHA-256 `2fca2f930861acf87e53770812472554bfa756c199e4ef1effc7aa278ac35f37`. Whole-module decoding and canonical initialization are proved, while complete WASM interpreter correctness remains open. The proof exposed the native18 guard mismatch and native28 name-search defect; these are distinct from the impossible BIOS premise in the legacy 8086 theorem.
