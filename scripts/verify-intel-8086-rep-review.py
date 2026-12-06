#!/usr/bin/env python3
"""Check the immutable source/reference bindings of a REP source review."""
import hashlib
import json
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / 'evidence/intel-8086-rep-review.json').read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
head = manifest['source_snapshot']
subprocess.run(['git', 'merge-base', '--is-ancestor', head, 'HEAD'], cwd=root, check=True)
for path, expected in manifest['source_sha256'].items():
    data = subprocess.check_output(['git', 'show', head + ':' + path], cwd=root)
    assert sha(data) == expected, path
for ref in manifest['references']:
    assert sha((root / ref['path']).read_bytes()) == ref['sha256'], ref['path']
binary = subprocess.check_output(['git', 'show', head + ':machine/sectorlisp.bin'], cwd=root)
assert len(binary) == 512
for site in manifest['reviewed_instruction_sites']:
    wanted = bytes.fromhex(site['bytes'])
    assert binary[site['offset']:site['offset'] + len(wanted)] == wanted, site
assert manifest['scope']['actual_rep_core_integration_verified'] is False
assert manifest['scope']['interrupt_interleavings_modeled'] is False
assert manifest['scope']['architecture_hardware_correctness_proved'] is False
assert manifest['scope']['whole_gc_verified'] is False
assert manifest['scope']['binary_verified'] is False
print(json.dumps({'source_snapshot': head, 'references_verified': len(manifest['references']),
                  'instruction_sites_verified': len(manifest['reviewed_instruction_sites']),
                  'source_bindings_verified': True, 'hardware_proof': False,
                  'local_lean_execution': False}))
