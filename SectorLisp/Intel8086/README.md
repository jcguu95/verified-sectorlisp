# General 8086 module boundary

New Lean modules in this directory use `namespace SectorLisp.Intel8086`. See [the architectural plan](../../docs/general8086-architecture-plan.md) and [open coverage ledger](../../docs/verification-archive.md#historical-records).

This directory currently contains no qualified general-8086 implementation. Root provides State/MemoryIO/control interfaces, A provides action/flags semantics, B provides addressing/prefix/decoder semantics. The owner integrates only reviewed batches and records remote host LSP and formal artifact evidence. Existing `SectorLisp/X86` and its completed certificate remain unchanged.

A formal module consumes actual sealed parents, never copied duplicate public declarations. LSP virtual documents and writer output artifacts stay isolated. `LegacyBridge.lean` is the eventual explicit link to the existing used subset; no implicit equivalence is assumed.
