#!/usr/bin/env python3
"""Check receipt-bound fixed bytes and scoped Lean evidence; do not run Lean."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads((root/path).read_text())
receipt = read('evidence/machine-build-r1-v1-receipt.json')
assert receipt['state']=='succeeded' and receipt['exit_code']==0
assert sha(root/receipt['source_path']) == receipt['source_sha256']
log = root/'evidence/machine-build-r1-v1-log.log'
assert sha(log) == receipt['output_sha256']
lines = [l for l in log.read_text().splitlines() if l.startswith('MACHINE_BUILD_RESULT ')]
assert len(lines)==1
result = json.loads(lines[0].split(' ',1)[1])
checkpoint = read('evidence/machine-build-artifacts.json')
for key,value in result.items():
    assert checkpoint[key]==value
archive = root/checkpoint['archive_verification_path']
assert sha(archive) == result['archive_sha256']
manifest = read('machine/build-manifest.json')
assert sha(root/'machine/build-manifest.json')==result['manifest_sha256']
assert manifest['repo_head']==receipt['repo_head']
upstream = read('upstream-manifest.json')
assert manifest['upstream_commit']==upstream['commit']
assert manifest['source_sha256']==sha(root/'upstream/sectorlisp.S')==upstream['files']['sectorlisp.S']
assert manifest['linker_script_sha256']==sha(root/'upstream/sectorlisp.lds')==upstream['files']['sectorlisp.lds']
for name,expected in manifest['files'].items():
    assert sha(root/checkpoint['archive_checkpoint']/name)==expected
binary = (root/'machine/sectorlisp.bin').read_bytes()
assert sha(root/'machine/sectorlisp.bin')==result['binary_sha256']==manifest['binary_sha256']
assert len(binary)==result['binary_size']==512 and binary[-2:]==b'\x55\xaa'
source = (root/'SectorLisp/X86/Binary.lean').read_text()
literal = source.split('def bytes : List Nat := [',1)[1].split(']',1)[0]
values = [int(x.strip(),16) for x in literal.split(',') if x.strip()]
assert bytes(values)==binary
assert 'def sha256 : String := "'+result['binary_sha256']+'"' in source
for name,offset in manifest['entrypoints'].items():
    key='boot' if name=='_start' else name[0].lower()+name[1:]
    assert re.search(r'def '+key+r'Offset : Nat := '+str(offset)+r'\b',source)
sites = read('machine/instruction-sites.json')
assert sites['entrypoints']==manifest['entrypoints']
for site in sites['sites']:
    assert binary[site['offset']:site['offset']+site['length']].hex()==site['bytes']
# Independent entry decoding is required at the immediate-overlap Cdr site.
assert {s['offset'] for s in sites['sites']} >= {383,384,385}
jobs = ['machine-bytes-r1-v1','machine-state-r1-v1','machine-core-r1-v1','machine-core-audit-r1-v1']
allowed={'propext','Classical.choice','Quot.sound'}
records=[]
for job in jobs:
    r=read('evidence/'+job+'-receipt.json')
    assert r['state']=='succeeded' and r['exit_code']==0
    assert sha(root/r['source_path'])==r['source_sha256']
    assert sha(root/r['artifact_path'])==r['artifact_sha256']
    path=root/('evidence/'+job+'-log.log')
    assert sha(path)==r['output_sha256']
    assert 'sorryAx' not in path.read_text()
    dependencies=[]
    for theorem,detail in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",path.read_text()):
        groups=re.findall(r'\[([^\]]*)\]',detail)
        axioms=groups[0].split(', ') if groups else []
        assert set(axioms)<=allowed
        dependencies.append({'theorem':theorem,'axioms':axioms})
    assert dependencies
    records.append({'job_id':job,'receipt_repo_head':r['repo_head'],'source_sha256':r['source_sha256'],
                    'artifact_sha256':r['artifact_sha256'],'log_sha256':r['output_sha256'],
                    'declarations':dependencies})
saved=read('evidence/machine-core-artifact-archive.json')
assert {r['job_id'] for r in saved['artifacts']}==set(jobs)
for item in saved['artifacts']:
    r=read('evidence/'+item['job_id']+'-receipt.json')
    assert sha(root/item['path'])==item['sha256']==r['artifact_sha256']
bundle=saved['source_bundle']
assert sha(root/bundle['path'])==bundle['sha256']
assert subprocess.check_output(['git','bundle','list-heads',bundle['path']],cwd=root,text=True).strip()==bundle['heads']
for path in [root/'SectorLisp/X86.lean',*(root/'SectorLisp/X86').glob('*.lean')]:
    assert not re.search(r'\b(sorry|admit|axiom)\b',path.read_text()),path
(root/'evidence/machine-core-axiom-audit.json').write_text(json.dumps(records,indent=2)+'\n')
report={'fixed_binary_sha256':result['binary_sha256'],'binary_size':512,'build_job':receipt['job_id'],
        'fixed_binary_pinned':True,'fixed_byte_facts_kernel_checked':True,
        'cons_opcode_decoding_kernel_checked':True,'core_instruction_actions_defined':True,
        'architectural_specification_audited':False,'instruction_subset_complete':False,
        'cons_machine_refinement_verified':False,'gc_machine_refinement_verified':False,
        'evaluator_machine_refinement_verified':False,'symbols_io_bios_verified':False,
        'binary_verified':False,'local_lean_execution':False,
        'axiom_declaration_records':sum(len(r['declarations']) for r in records),'lean_jobs':jobs}
(root/'evidence/machine-core-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
