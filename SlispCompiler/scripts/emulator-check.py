#!/usr/bin/env python3
"""remote host only: regenerate current compiler images, then test with Unicorn.

This independent entry does not build or execute the unfinished host REPL.
"""
import concurrent.futures,hashlib,json,shutil,subprocess
from pathlib import Path

root=Path(__file__).resolve().parents[1]
subprocess.run(['/usr/bin/python3.9',str(root/'scripts/build.py'),'--check-only','--compiler-only'],cwd=root,check=True)
for directory in ['full-oracles','full-errors']:
    shutil.rmtree(root/'build'/directory,ignore_errors=True)
    (root/'build'/directory).mkdir(parents=True)

def worker(index):
    result=subprocess.run([str(root/'scripts/lean'),'--run','FullTests.lean',str(index),'4'],
        cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (root/f'build/emulator-model-output-{index}.txt').write_text(result.stdout)
    print(result.stdout,flush=True)
    return result

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    results=list(pool.map(worker,range(4)))
for result in results:result.check_returncode()
checks=sum(line.startswith('PASS full native/original') for result in results for line in result.stdout.splitlines())
assert checks==256,checks
subprocess.run(['/usr/bin/python3.9',str(root/'scripts/full_native_oracle.py')],cwd=root,check=True)
oracle=json.loads((root/'build/full-native-oracle-report.json').read_text())
assert len(oracle['cases'])==128 and len(oracle['capacities'])==5
paths=[root/'SlispCompiler.lean',root/'Main.lean',root/'FullTests.lean',root/'model-pins.json']
paths += [p for p in sorted((root/'SlispCompiler').glob('*.lean')) if p.name!='Repl.lean']
paths += [root/'scripts'/name for name in ['emulator-check.py','native_oracle.py','full_native_oracle.py']]
report={'status':'tested-not-proved','emulator':oracle['emulator'],
    'full_model_checks':checks,'independent_cases':128,'capacity_cases':5,
    'official_binary_sha256':hashlib.sha256((root/'upstream/sectorlisp.bin').read_bytes()).hexdigest(),
    'oracle_report_sha256':hashlib.sha256((root/'build/full-native-oracle-report.json').read_bytes()).hexdigest(),
    'source_sha256':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}
(root/'build/emulator-check-report.json').write_text(json.dumps(report,indent=2)+'\n')
print('CURRENT COMPILER: 128/128 independent Unicorn cases, 256/256 model checks, 5/5 capacity cases passed',flush=True)
