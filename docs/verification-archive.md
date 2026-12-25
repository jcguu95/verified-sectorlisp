# Historical verification archive

Proof sources, exact toolchain/dependency pins and all 40 fresh entry commands remain in [audit.md](../audit.md). Generated `evidence/` directories are ignored at every depth and removed from all three branch histories. Historical records are archival data, not substitutes for rechecking current sources.

The original records and complete pre-cleanup history are preserved as [GitHub Release assets](https://github.com/jcguu95/verified-sectorlisp/releases/tag/verification-archive-before-slim-20261225). The archive tag is an independent root commit; it does not keep the old evidence objects reachable in Git.

- [Evidence archive](https://github.com/jcguu95/verified-sectorlisp/releases/download/verification-archive-before-slim-20261225/evidence-cleanup-backup.tar.gz): all 8,077 original files, 322,199,796 uncompressed bytes. Every member was read back and hash checked. SHA-256: `51f5dcdb5e199e88f761d46751fc6816dd8e6f56db2365a41b471699325b9dab`.
- [Full history bundle](https://github.com/jcguu95/verified-sectorlisp/releases/download/verification-archive-before-slim-20261225/history-before-slim.bundle): all three original branches and 1,999 commits through the README eleven-entry preview. The bundle was actually restored and passed `git fsck`. SHA-256: `87940f4ca403bd4e7fc9960a0916e005826ed01dd18376581c531ec9ab8fa9b4`.

To restore the pre-cleanup Git repository after downloading its bundle:

```sh
git clone history-before-slim.bundle restored-sectorlisp
```

## Historical records and rebuild inputs

Documents that previously linked a generated receipt link here. Original paths, source hashes and complete files remain in the archive and history bundle. Historical scripts still read and write local evidence directories; restore the evidence archive into a checkout to replay them. Their outputs remain ignored. The current proof-entry commands in `audit.md` do not need the evidence archive.

The browser runtime builder needs the retained `sLispCompiler/evidence/wasm-acceptance-01-artifacts.tar.gz` input, with its existing SHA-256 pin. Restore that member before rebuilding, or supply its path with `build.py --archive PATH`. Shipped HTML, WAT, WASM and all proof sources remain in Git.

The records include the legacy firmware-premise defect and the original build outcomes. Archiving them does not repair that legacy theorem or establish complete WASM interpreter correctness.

Work aided by Muse Spark and Codex.
