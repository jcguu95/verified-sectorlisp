#!/usr/bin/env python3
"""Archive checked staging proof/import artifacts; never run Lean locally."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from git_blob_reader import GitBlobReader

root=Path(__file__).resolve().parents[1]
blob_reader = GitBlobReader(root)
job=sys.argv[1] if len(sys.argv)>1 else 'machine-gc-staging-r1-v2'
prefix=sys.argv[2] if len(sys.argv)>2 else 'machine-gc-staging'
assert prefix in {'machine-gc-staging','machine-gc-stack','machine-runtime-code','machine-gc-enter','machine-gc-frames','machine-runtime-gc','machine-forward-bytes','machine-gc-move-bytes','machine-gc-continue','machine-gc-finish','machine-byte-alu','machine-gc-footprint','machine-gc-recursion-frames'}
checkpoint=root/('.lake/checkpoints/'+prefix)
checkpoint.mkdir(parents=True,exist_ok=True)
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path): return json.loads(path.read_text())
def immutable_copy(source,target):
    if target.exists(): assert sha(target)==sha(source),str(target)
    else: target.write_bytes(source.read_bytes())
def closure(path,seen):
    if path in seen: return
    seen.add(path)
    for name in re.findall(r'^import (SectorLisp[^\s]+)',(root/path).read_text(),re.M):
        closure(name.replace('.','/')+'.lean',seen)
main=read(root/('evidence/'+job+'-receipt.json'))
assert main['state']=='succeeded' and main['exit_code']==0
sources=set()
closure(main['source_path'],sources)
receipts=[read(p) for p in (root/'evidence').glob('*-receipt.json')]
artifacts=[]
for source in sorted(sources):
    path=root/('.lake/build/lib/lean/'+source.removesuffix('.lean')+'.olean')
    matches=[r for r in receipts if r.get('state')=='succeeded' and r.get('exit_code')==0
             and r.get('source_path')==source and r.get('source_sha256')==sha(root/source)
             and r.get('artifact_sha256')==sha(path)]
    assert matches,source
    if source==main['source_path']: r=main
    else: r=sorted(matches,key=lambda r:(r['finished_at_utc'],r['job_id']))[-1]
    target=checkpoint/(r['job_id']+'-'+path.name)
    immutable_copy(path,target)
    artifacts.append({'job_id':r['job_id'],'source_path':source,'source_sha256':r['source_sha256'],
                      'path':str(target.relative_to(root)),'sha256':sha(target)})
bundle=checkpoint/'source.bundle'
if not bundle.exists(): immutable_copy(Path('/tmp/slispprover-recursive.bundle'),bundle)
heads=subprocess.check_output(['git','bundle','list-heads',str(bundle)],cwd=root,text=True).strip()
assert heads==main['repo_head']+' HEAD'
archive={'main_job':job,'artifacts':artifacts,'source_bundle':{'path':str(bundle.relative_to(root)),
         'sha256':sha(bundle),'heads':heads}}
(root/('evidence/'+prefix+'-artifact-archive.json')).write_text(json.dumps(archive,indent=2)+'\n')
for name in ['source-pins.sha256','source-and-imports.sha256']:
    data=blob_reader.read_verification_input(main['repo_head'], name)
    (root/('evidence/'+prefix+'-'+name)).write_bytes(data)
print(json.dumps({'archived_artifacts':len(artifacts),'main_job':job,'bundle_head':heads}))
