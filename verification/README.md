# Verification metadata

- `compute-inputs.json`: recorded compute inputs and source provenance.
- `source-pins.sha256`: recorded source hashes.
- `source-and-imports.sha256`: recorded source and imported artifact hashes.

Paths inside these files are relative to the repository root. Moving the files does not refresh their recorded hashes or establish a new verification result. Run checksum checks from the repository root.

Archive scripts read these files from the receipt's recorded commit, supporting both this directory and the former root paths. Large verification archives and internal work logs are retained separately from Git. See [verification archives](../docs/verification-archive.md).
