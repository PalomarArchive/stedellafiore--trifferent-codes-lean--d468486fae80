#!/usr/bin/env python3
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
free=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected=set(re.findall(r'^#print axioms (\S+)',Path('CheckAxioms.lean').read_text(),re.M))
assert expected==({n for n,_ in rows}|set(free)), 'Missing or unexpected axiom audit rows'
for n,axioms in rows:
    assert {a.strip() for a in axioms.split(',') if a.strip()}<=allowed,(n,axioms)
print(f'PASS: axiom audit for {len(expected)} declarations')
