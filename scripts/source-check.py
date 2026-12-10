#!/usr/bin/env python3
"""Direct Sector Lisp interpreter acceptance. All Lean execution runs on remote host."""
import subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
subprocess.run(['/usr/bin/python3.9',str(root/'scripts/build.py'),'--check-only','--source-build-only'],cwd=root,check=True)
subprocess.run([str(root/'scripts/lean'),'--run','SourceTests.lean'],cwd=root,check=True)
