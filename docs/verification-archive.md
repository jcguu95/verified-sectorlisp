# Verification archives

The current theorem-entry commands are listed in [audit.md](../audit.md). Generated `evidence/` directories are ignored. Historical records are archival data; current-source validation is recorded separately.

The [release](https://github.com/jcguu95/verified-sectorlisp/releases/tag/verification-archive-before-slim-20261225) provides a redacted evidence archive. Private operational files and dependency execution artifacts have been removed; archive headers are normalized. The original full-history bundle is no longer publicly distributed.

- [Evidence archive](https://github.com/jcguu95/verified-sectorlisp/releases/download/verification-archive-before-slim-20261225/evidence-cleanup-backup.tar.gz). SHA-256: `2ef9d3a5e476468c2fd2f546ddaff3f87249b9a8a493592ea34bc783e056e3ed`.
- [Archive manifest](https://github.com/jcguu95/verified-sectorlisp/releases/download/verification-archive-before-slim-20261225/evidence-cleanup-backup.manifest.json) records the new nested-archive hashes and retained inputs.

## Historical records

Documents that previously linked generated receipts link here. Retained reports may contain their original source hashes and revisions. Text redaction and repackaging change archive hashes; retained reports do not establish a new test or proof result.

## Rebuild inputs

After downloading the evidence archive, restore the required inputs at their recorded relative paths:

```sh
tar -xzf evidence-cleanup-backup.tar.gz sLispInterpreter/evidence/split-validation-artifacts.tar.gz sLispCompiler/evidence/wasm-acceptance-01-artifacts.tar.gz wasm-interpreter-proof/evidence/legacy-interpreter-4612.wasm
```

The compiler's Wasm checks read `build/wasm-reference.tar.gz`; copy the restored source-interpreter archive to that path before running them. The browser builder and corpus extractor accept `--archive PATH`. Their committed pins must match the release manifest. Shipped HTML, WAT, WASM and proof sources remain in Git. The three current theorem checks do not require the evidence archive.

[Browser validation](browser-validation.md) gives the complete input restoration, build and test commands, including the pinned legacy module required by the guard regression.

Work aided by Muse Spark and Codex.
