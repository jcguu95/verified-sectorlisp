#!/usr/bin/env python3
"""Read-only corpus audit; this is not Lean compute or semantic validation."""
import json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
manifest=json.loads((root/'tests/coverage.json').read_text())
ids=set();declared=set();pending=[]
for row in manifest['cases']:
    assert row['id'] not in ids,row['id']
    ids.add(row['id'])
    for key in ['input','expected']:
        if row[key]:assert (root/'tests'/row[key]).is_file(),row[key]
    assert row['features'],row['id']
    declared.update(row['features'])
    if row['status'].startswith('pending'):pending.append(row['id'])
required=['QUOTE','CAR','CDR','CONS','ATOM','EQ','COND','LAMBDA','READ','PRINT',
          'dynamic environment','recursion','function values','car-first GC and sharing']
assert all(feature in declared for feature in required)
print(json.dumps({'corpus_entries':len(ids),'declared_required_features':required,
                  'pending':pending,'semantic_execution_verified':False,
                  'full_suite_recorded_status':manifest.get('full_suite',{}).get('status'),
                  'note':'This audit reads declarations; recorded execution status comes from remote host evidence.'},indent=2))
