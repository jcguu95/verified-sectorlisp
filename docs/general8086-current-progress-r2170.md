# General8086 progress — 2026-12-10T03:51:49-06:00

This snapshot covers Intel 1979 manual 9800722-03, printed 2-3..2-72 and 4-18..4-37. The full manual semantics goal remains ACTIVE; module compilation is not page or clause completion.

```text
Full 90-page architecture semantics — IN PROGRESS
├── Source identity and coverage inventory
│   ├── 1318/1318 raw spans classified; 35/35 batches exact SHA verified
│   ├── 372/372 selected requirements source identity joined (344 original +28 new)
│   ├── 351 encoding rows, 58 unused forms, 256 first-byte cells indexed
│   ├── 256/256 Table4-14 cells visually transcribed; C-row conflict claim RETRACTED
│   ├── 18/18 selected graphical spans visually reviewed; visual review ≠ semantics proof
│   └── Current definition/effect/proof correspondence still IN PROGRESS
├── Canonical architecture module batch
│   ├── 51/51 exact current sources/artifacts/receipts/clean import archives SEALED
│   ├── DecimalAction/DecimalSignAdapter/BusControl old r5 evidence retained as historical
│   └── Original SectorLisp/X86 unchanged from frozen 69cb3b1c
├── Integrated fetch, execution and request histories
│   ├── Native85: actual current-version zero errors
│   ├── Native92: actual current-version2 zero errors;352 standard-axiom messages verified
│   ├── Cursor anchor/phase-aware history/ordinary next-IP drafts: SOURCE ONLY
│   └── Full RESET/interrupt/IRET/REP/WAIT/HLT integration and correspondence OPEN
└── remote host environment
    ├── Formal1147: 51-module queue completed; no replay
    ├── Old root1554: UNKNOWN, retained; not cancelled or replayed
    └── New root36185: runtime/source/artifacts verified, LSP initialized
        Lean PID1799426 / runner1799335; native92 step2/version2
```

Formal registry: `evidence/general8086-current51-exact-transitive-formal-registry-r2167.json`. Each current module has matching source and artifact pins, succeeded receipt, and an archive whose transitive import hashes still match current pins. Exactly three stale r5 seals are excluded.

Source inventory and structural join: `evidence/general8086-manual-full-classification-r2156/`. Current correspondence missing report is retained there. 29 historical source SHA differences and20 formerly unresolved symbols are now located in current sources; this does not close the requirements. Native100 with8additional cursor/execution proof modules is submitted to the same PID and its result is pending.

Table4-14 correction: the first visual audit incorrectly aligned the C row. The detailed zoom with column headers confirms C0/C1/C8/C9 blank, C2/C3 RET, C4 LES, C5 LDS, C6/C7 MOV, CA/CB far RET, consistent with Table4-13. The old report remains immutable; the retraction is explicit and independently viewed by root. A3 literal AL/word-AX wording is a separate documentary issue.

Remaining work includes exact requirement-to-relation correspondence, initial/phase-aware fetch cursor invariants, complete integrated instruction/request/interrupt/RESET histories, and the source-required execution-order/timing boundaries and nonunique behavior profiles. The number of fully closed manual pages remains unspecified (`null`). No emulator product is included.
