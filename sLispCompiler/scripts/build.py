#!/usr/bin/env python3
"""Run only through remote host detached compute. Compile the exact import closure."""
import concurrent.futures,hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
if '--source-only' in sys.argv:
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/source-check.py')],check=True)
    raise SystemExit(0)
if '--interpreter-only' in sys.argv:
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/interpreter-check.py')],check=True)
    raise SystemExit(0)
if '--emulator-only' in sys.argv:
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/emulator-check.py')],check=True)
    raise SystemExit(0)
if '--fuzz-only' in sys.argv:
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/fuzz-emulator.py')],check=True)
    raise SystemExit(0)
OUT=ROOT/'.lake/build/lib/lean'
OUT.mkdir(parents=True,exist_ok=True)
visited=set(); ordered=[]
def visit(mod):
    if mod in visited or mod=='Std' or mod.startswith('Lean'):return
    path=ROOT.joinpath(*mod.split('.')).with_suffix('.lean')
    if not path.exists():raise RuntimeError(f'missing module {mod}')
    visited.add(mod)
    for dep in re.findall(r'^import\s+(\S+)',path.read_text(),re.M):visit(dep)
    ordered.append((mod,path))
roots = ['SlispInterpreter','SourceMain','SourceTests'] if '--source-build-only' in sys.argv else (
    ['X86Main','X86Tests'] if '--interpreter-build-only' in sys.argv else (
    ['SlispCompiler','Main','FullTests'] if '--compiler-only' in sys.argv else
    ['SlispCompiler','Main','Tests','BiosTests','FullTests','ReplMain','ReplTests']))
for mod in roots:visit(mod)
for mod,path in ordered:
    dest=OUT.joinpath(*mod.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    stamp=dest.with_suffix('.source-sha')
    deps=re.findall(r'^import\s+(\S+)',path.read_text(),re.M)
    needs=not dest.exists() or not stamp.exists() or stamp.read_text()!=digest
    if not needs:
        needs=any(OUT.joinpath(*d.split('.')).with_suffix('.olean').exists() and OUT.joinpath(*d.split('.')).with_suffix('.olean').stat().st_mtime>dest.stat().st_mtime for d in deps)
    if needs:
        print('COMPILE '+mod,flush=True)
        subprocess.run([str(ROOT/'scripts/lean'),'-o',str(dest),str(path.relative_to(ROOT))],check=True)
        stamp.write_text(digest)
print('Compiled import closure:',len(ordered),'modules',flush=True)
if '--check-only' not in sys.argv:
    (ROOT/'build').mkdir(exist_ok=True)
    repl=subprocess.run([str(ROOT/'scripts/lean'),'--run','ReplTests.lean'],text=True,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(repl.stdout,flush=True)
    (ROOT/'build/repl-test-output.txt').write_text(repl.stdout)
    repl.check_returncode()
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/repl-main-tests.py')],check=True)
    if '--repl-only' in sys.argv:
        raise SystemExit(0)
    tests=subprocess.run([str(ROOT/'scripts/lean'),'--run','Tests.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(tests.stdout,flush=True)
    (ROOT/'build').mkdir(exist_ok=True)
    (ROOT/'build/test-output.txt').write_text(tests.stdout)
    tests.check_returncode()
    demo=ROOT/'examples/first-atom.lisp'
    (ROOT/'build').mkdir(exist_ok=True)
    subprocess.run([str(ROOT/'scripts/lean'),'--run','Main.lean',str(demo),'build/first-atom.bin'],check=True)
    binary=ROOT/'build/first-atom.bin'
    metadata=ROOT/'build/first-atom.bin.json'
    report={'toolchain':'leanprover/lean4:v4.35.0-rc3','modules':len(ordered),'source_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for _,p in ordered},'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'binary_bytes':binary.stat().st_size,'metadata_sha256':hashlib.sha256(metadata.read_bytes()).hexdigest(),'status':'tested-not-proved','full_language_complete':False,'corpus_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((ROOT/'tests').rglob('*')) if p.is_file()},'test_output_sha256':hashlib.sha256(tests.stdout.encode()).hexdigest(),'passing_lines':sum(line.startswith('PASS ') for line in tests.stdout.splitlines())}
    (ROOT/'build/test-report.json').write_text(json.dumps(report,indent=2)+'\n')
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/native_oracle.py')],check=True)
    bios=subprocess.run([str(ROOT/'scripts/lean'),'--run','BiosTests.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(bios.stdout,flush=True)
    (ROOT/'build/bios-test-output.txt').write_text(bios.stdout)
    bios.check_returncode()
    # Independent cases run in four task-owned Lean processes on the remote host.
    # Every worker still executes the unchanged target model and original bytes.
    shutil.rmtree(ROOT/'build/full-oracles',ignore_errors=True)
    (ROOT/'build/full-oracles').mkdir()
    def full_worker(index):
        output=[]
        with subprocess.Popen([str(ROOT/'scripts/lean'),'--run','FullTests.lean',str(index),'4'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as process:
            for line in process.stdout:
                print(line,end='',flush=True);output.append(line)
            process.wait()
            (ROOT/f'build/full-test-output-{index}.txt').write_text(''.join(output))
            return process.returncode,''.join(output)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results=list(pool.map(full_worker,range(4)))
    (ROOT/'build/full-test-output.txt').write_text(''.join(output for _,output in results))
    if any(rc for rc,_ in results):raise RuntimeError('full differential worker failed; see per-worker output')
    full_checks=sum(line.startswith('PASS full native/original') for _,output in results for line in output.splitlines())
    print(f'ALL {full_checks} FULL NATIVE MODEL CHECKS PASSED ACROSS FOUR SHARDS',flush=True)
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/full_native_oracle.py')],check=True)
    independent=json.loads((ROOT/'build/full-native-oracle-report.json').read_text())
    assert full_checks==256,('missing model checks',full_checks)
    report.update({'full_suite_status':'passed','full_cases':len(independent['cases']),
        'full_model_checks':full_checks,'independent_full_cases':len(independent['cases']),
        'independent_capacity_cases':len(independent['capacities']),
        'full_language_complete':False,
        'coverage_claim':'finite tests of all declared rule families, not exhaustive inputs or a proof',
        'full_test_output_sha256':hashlib.sha256((ROOT/'build/full-test-output.txt').read_bytes()).hexdigest(),
        'full_native_oracle_report_sha256':hashlib.sha256((ROOT/'build/full-native-oracle-report.json').read_bytes()).hexdigest()})
    (ROOT/'build/test-report.json').write_text(json.dumps(report,indent=2)+'\n')
