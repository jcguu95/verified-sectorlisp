# Progress trees and code maps

One tree for each main entry in the [project README](../README.md). Completed branches remain here as a guide to the implementation, central theorems and explicit contracts.

A checked node means its stated scope is complete. An unchecked parent remains open even when some children are checked. Implementation, finite tests, formal proof and public-source delivery are recorded separately; a passing test does not establish a theorem. Source links point to the relevant definition or theorem line.

- [Sector Lisp evaluation, GC and I/O](sectorlisp-semantics.md)
- [8086 machine execution](8086-semantics.md)
- [WebAssembly machine and runtime semantics](wasm-semantics.md)
- [Sector Lisp → 8086 compiler](compiler-8086.md)
- [Sector Lisp → WebAssembly compiler backend](compiler-wasm.md)
- [Original 8086 interpreter](interpreter-8086.md)
- [Our Lean interpreter](interpreter-lean.md)
- [Our WebAssembly interpreter](interpreter-wasm.md)

The complete Wasm interpreter proof is in progress. Its current completed branches and remaining obligations are recorded in the Wasm interpreter tree.
