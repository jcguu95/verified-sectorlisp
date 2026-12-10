# Sector Lisp regression corpus

`positive/` contains executable compiler inputs and independently stated expected
results. Some first-milestone inputs use the PROGRAM metadata container; the
canonical Sector Lisp wrapper is required separately in `pending/`.

`rejected/` covers current frontend errors and subset restrictions. A rejection
of a valid full-language program does not satisfy semantic coverage.

`pending/` contains required full-language cases. They are not passing tests,
not skipped successes, and remain part of the completion requirements. Cases
without expected output need a concrete BIOS input/return profile or raw heap
fixture before execution. `coverage.json` tracks each case and its semantic
features; it is a roadmap, not proof of coverage or a test receipt.

Every regression run compares source evaluation and actual 8086 byte execution,
including pointer identity and heap state. Full-language completion requires
all applicable pending cases to become executable with checked expectations.

`bios-fixtures.json` gives keyboard streams, expected emitted bytes and selected
raw AX expectations for READ/PRINT baseline tests. `BiosTests.lean` uses actual
INT/IRET data actions with a declared preserving firmware profile. These fixtures
are not native compiler passes until compiler I/O support is implemented.
