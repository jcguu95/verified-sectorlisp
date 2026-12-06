"""Check immutable historical machine artifacts against their receipt source commits."""
import hashlib
from functools import lru_cache
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

@lru_cache(maxsize=None)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def historical_source(receipt):
    data = subprocess.check_output(['git','show',receipt['repo_head']+':'+receipt['source_path']],cwd=ROOT)
    assert hashlib.sha256(data).hexdigest()==receipt['source_sha256']
    return data.decode()

def verify_historical(receipt, archive_name):
    archive = json.loads((ROOT/'evidence'/archive_name).read_text())
    items = [a for a in archive['artifacts'] if a['job_id']==receipt['job_id']]
    assert len(items)==1
    item=items[0]
    assert digest(ROOT/item['path'])==item['sha256']==receipt['artifact_sha256']
    bundle=archive['source_bundle']
    assert digest(ROOT/bundle['path'])==bundle['sha256']
    heads=subprocess.check_output(['git','bundle','list-heads',bundle['path']],cwd=ROOT,text=True).strip()
    assert heads==bundle['heads']
    bundle_head=heads.split()[0]
    subprocess.run(['git','merge-base','--is-ancestor',receipt['repo_head'],bundle_head],cwd=ROOT,check=True)
    return historical_source(receipt)

ARCHIVES = {
    'machine-bytes-r1-v1':'machine-core-artifact-archive.json',
    'machine-state-r1-v1':'machine-core-artifact-archive.json',
    'machine-core-r1-v1':'machine-core-artifact-archive.json',
    'machine-core-audit-r1-v1':'machine-core-artifact-archive.json',
    'machine-memory-r1-v2':'machine-cons-artifact-archive.json',
    'machine-loaded-code-r1-v3':'machine-cons-artifact-archive.json',
    'machine-cons-r1-v2':'machine-cons-artifact-archive.json',
    'machine-cons-audit-r1-v1':'machine-cons-artifact-archive.json',
    'machine-heap-rep-r1-v2':'machine-heap-artifact-archive.json',
    'machine-heap-rep-audit-r1-v1':'machine-heap-artifact-archive.json',
    'machine-gc-core-r1-v1':'machine-gc-artifact-archive.json',
    'machine-gc-loaded-r1-v1':'machine-gc-artifact-archive.json',
    'machine-gc-cons-r1-v1':'machine-gc-artifact-archive.json',
    'machine-gc-heap-r1-v1':'machine-gc-artifact-archive.json',
    'machine-gc-stop-r1-v3':'machine-gc-artifact-archive.json',
    'machine-gc-audit-r1-v1':'machine-gc-artifact-archive.json',
    'machine-gc-staging-r1-v2':'machine-gc-staging-artifact-archive.json',
    'machine-gc-stack-r1-v2':'machine-gc-stack-artifact-archive.json',
    'machine-runtime-code-r1-v2':'machine-runtime-code-artifact-archive.json',
    'machine-gc-enter-r1-v2':'machine-gc-enter-artifact-archive.json',
    'machine-gc-frames-r1-v4':'machine-gc-frames-artifact-archive.json',
    'machine-runtime-gc-r1-v1':'machine-runtime-gc-artifact-archive.json',
    'machine-forward-bytes-r1-v3':'machine-forward-bytes-artifact-archive.json',
    'machine-gc-move-bytes-r1-v2':'machine-gc-move-bytes-artifact-archive.json',
    'machine-gc-continue-r1-v2':'machine-gc-continue-artifact-archive.json',
    'machine-gc-finish-r1-v2':'machine-gc-finish-artifact-archive.json',
    'machine-byte-alu-r1-v1':'machine-byte-alu-artifact-archive.json',
    'machine-gc-footprint-r1-v2':'machine-gc-footprint-artifact-archive.json',
}
