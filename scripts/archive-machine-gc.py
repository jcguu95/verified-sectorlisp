#!/usr/bin/env python3
"""Archive already checked remote host artifacts and their audit source bundle; no Lean."""
import hashlib
import json
import subprocess
from pathlib import Path

root=Path(__file__).resolve().parents[1]
jobs=['gc-model-v1','machine-bytes-r1-v1','machine-state-r1-v1','machine-memory-r1-v2',
      'machine-gc-core-r1-v1','machine-gc-loaded-r1-v1','machine-gc-cons-r1-v1',
      'machine-gc-heap-r1-v1','machine-gc-stop-r1-v3','machine-gc-audit-r1-v1']
checkpoint=root/'.lake/checkpoints/machine-gc'
checkpoint.mkdir(parents=True,exist_ok=True)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def immutable_copy(source,target):
    if target.exists():
        assert target.read_bytes()==source.read_bytes(),target
    else:
        target.write_bytes(source.read_bytes())
artifacts=[]
for job in jobs:
    r=json.loads((root/('evidence/'+job+'-receipt.json')).read_text())
    assert r['state']=='succeeded' and r['exit_code']==0
    source=root/r['artifact_path']
    assert sha(source)==r['artifact_sha256']
    # GC.olean and X86/Gc.olean collide on a case-insensitive filesystem.
    target=checkpoint/(job+'-'+Path(r['artifact_path']).name)
    immutable_copy(source,target)
    artifacts.append({'job_id':job,'path':str(target.relative_to(root)),
                      'sha256':sha(target)})
bundle=checkpoint/'source.bundle'
if not bundle.exists():
    immutable_copy(Path('/tmp/slispprover-recursive.bundle'),bundle)
heads=subprocess.check_output(['git','bundle','list-heads',str(bundle)],cwd=root,text=True).strip()
assert heads==r['repo_head']+' HEAD'
archive={'artifacts':artifacts,'source_bundle':{'path':str(bundle.relative_to(root)),
    'sha256':sha(bundle),'heads':heads}}
(root/'evidence/machine-gc-artifact-archive.json').write_text(json.dumps(archive,indent=2)+'\n')
for name in ['source-pins.sha256','source-and-imports.sha256']:
    data=subprocess.check_output(['git','show',r['repo_head']+':'+name],cwd=root)
    (root/('evidence/machine-gc-'+name)).write_bytes(data)
print(json.dumps(archive,indent=2))
