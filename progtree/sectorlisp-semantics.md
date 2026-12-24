# Sector Lisp evaluation, GC and I/O

[All progress trees](README.md) · [Project README](../README.md)

Completed specification branch. These are mathematical relations describing the pinned interpreter’s behavior; implementation correctness is recorded in the separate interpreter/compiler trees.

- [x] Formalize evaluation and its state/result/event observations.
  - [x] Eval: NIL, symbol lookup, QUOTE, COND and ordinary application — [Eval](../SectorLisp/AssemblyConcreteEval.lean#L20).
  - [x] Ordered argument evaluation and saved tails — [Evlis](../SectorLisp/AssemblyConcreteEval.lean#L46).
  - [x] Conditional selection and skipped clauses — [Evcon](../SectorLisp/AssemblyConcreteEval.lean#L60).
  - [x] Dynamic function application and primitive dispatch — [Apply](../SectorLisp/AssemblyConcreteEval.lean#L78).
- [x] Specify car-first garbage collection ([ABC garbage collector](https://justine.lol/sectorlisp2/)).
  - [x] Root/frontier and heap transformation — [CarFirstHeapCollect](../SectorLisp/AssemblyCarFirstGc.lean#L13).
  - [x] Connect the chosen profile to the existing collection relation — [car_first_heap_collect_erases](../SectorLisp/AssemblyCarFirstGc.lean#L21).
  - [x] Make collection part of ordinary application — [application rule](../SectorLisp/AssemblyCarFirstEval.lean#L31). GC semantics describes how cells and pointers change, as well as the resulting Lisp value.
- [x] Specify READ, including names, input consumption, cache and echo.
  - [x] Reader state — [ReaderState](../SectorLisp/AssemblyRead.lean#L21).
  - [x] Mutually recursive reader rules — [Read](../SectorLisp/AssemblyRead.lean#L69), [ReadObject](../SectorLisp/AssemblyRead.lean#L78), [ReadList](../SectorLisp/AssemblyRead.lean#L89).
  - [x] Ordered keyboard/echo events — [keyEvents](../SectorLisp/AssemblyRead.lean#L33) and [scanEvents](../SectorLisp/AssemblyRead.lean#L40).
- [x] Specify PRINT and ordered output.
  - [x] Symbol, object and proper/dotted list rules — [PrintObject](../SectorLisp/AssemblyPrint.lean#L54) and [PrintList](../SectorLisp/AssemblyPrint.lean#L69).
  - [x] Character requests and final semantic state — [characterRequests](../SectorLisp/AssemblyPrint.lean#L29) and [printedState](../SectorLisp/AssemblyPrint.lean#L111).

These relations concern finite specified derivations. They do not assert termination for every input or correctness of physical BIOS firmware.
