#!/usr/bin/env python3
"""Refresh source/input hashes; does not execute Lean or certify artifacts."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
metadata_path = root / 'verification' / 'compute-inputs.json'
metadata = json.loads(metadata_path.read_text())
upstream = json.loads((root / 'upstream-manifest.json').read_text())
sources = sorted([root / 'SectorLisp.lean', *(root / 'SectorLisp').rglob('*.lean'),
                  *(root / 'upstream' / name for name in upstream['files'])])
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

pins = {str(p.relative_to(root)): digest(p) for p in sources}
(root / 'verification' / 'source-pins.sha256').write_text(''.join(f'{h}  {p}\n' for p, h in pins.items()))
# Load immutable receipts once; each artifact uses the same provenance set.
receipts = [json.loads(p.read_text()) for p in (root / 'evidence').glob('*-receipt.json')]
for artifact in sorted((root / '.lake/build/lib/lean/SectorLisp').rglob('*.olean')):
    # Only use artifacts whose successful receipt binds the current source.
    rel = str(artifact.relative_to(root))
    source = 'SectorLisp/' + str(artifact.relative_to(root / '.lake/build/lib/lean/SectorLisp').with_suffix('.lean'))
    if source not in pins:
        continue
    artifact_hash = digest(artifact)
    if any(r.get('state') == 'succeeded' and r.get('source_path') == source
           and r.get('source_sha256') == pins[source]
           and r.get('artifact_sha256') == artifact_hash for r in receipts):
        pins[rel] = artifact_hash
(root / 'verification' / 'source-and-imports.sha256').write_text(''.join(f'{h}  {p}\n' for p, h in pins.items()))
metadata['sources_and_imported_artifacts'] = pins
metadata_path.write_text(json.dumps(metadata, indent=2) + '\n')
