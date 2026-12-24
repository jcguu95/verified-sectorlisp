# Sector Lisp Wasm interpreter proof

Work in progress. This separate Lean 4.36.0 project uses pinned Iris-Wasm semantics and reuses our pointer representation modules. The existing 8086 proof project's Lean version is unchanged.

Run `lake build SectorLispWasm` from this directory. The dependencies and all four transitive source revisions are pinned in `lakefile.toml`.

`SectorLispWasm/Primitives.lean` proves that actual `i32.eq` and unsigned tag-comparison reductions preserve encoded Lisp pointer equality and distinguish atoms from cells. It also lifts these reductions to `Wasm.Reduce`, preserving store and frame. `SectorLispWasm/Memory.lean` additionally proves in-bounds updates exist, preserve memory length, return the stored byte, and preserve other addresses of actual Iris-Wasm finite memory. The actual i32 byte serializer/deserializer roundtrip is also proved. All 13 new theorems passed kernel checking and axiom audit; see `evidence/`.

These are instruction-level and memory lemmas, not complete ATOM/EQ function contracts or interpreter correctness.

The exact interpreter module, allocation/GC, READ/PRINT host behavior, recursive evaluation and resource assumptions still need to be connected. Formal interpreter correctness remains *not established*.

*Work aided by Muse Spark, Codex, Claude.*
