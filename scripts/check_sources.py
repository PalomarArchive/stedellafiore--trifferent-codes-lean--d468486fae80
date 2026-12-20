#!/usr/bin/env python3
"""Static source-layout checks, not a replacement for Lean or Comparator."""
from pathlib import Path
import json, re, tomllib
root = Path(__file__).resolve().parents[1]
files = [p for p in root.rglob('*.lean') if not {'.git','.lake'}.intersection(p.relative_to(root).parts)]
for p in files:
    assert not p.is_symlink(), p
    lines = p.read_text().splitlines()
    assert lines[0] == 'module' and len(lines) <= 10000, p
c = (root/'Challenge.lean').read_text()
s = (root/'Solution.lean').read_text()
d = (root/'TrifferentCodes/Definitions.lean').read_text()
assert c.startswith(d+'\nnamespace Trifferent.Palomar\n'), 'Definition preludes diverge'
assert len(c.splitlines()) <= 300 and len(c.encode()) <= 32*1024
assert all(x.startswith('Mathlib.') for x in re.findall(r'^public import (.+)$',c,re.M))
assert not any(re.search(r'^\s*(?:public )?import Challenge\b',p.read_text(),re.M) for p in files)
config = json.loads((root/'comparator.json').read_text())
assert set(config) == {'challenge_module','solution_module','theorem_names','permitted_axioms'}
assert set(config['permitted_axioms']) == {'propext','Quot.sound','Classical.choice'}
assert (config['challenge_module'],config['solution_module']) == ('Challenge','Solution')
pat = r'^theorem (\w+)\b([\s\S]*?) := by\n'
cs, ss = (dict(re.findall(pat,v,re.M)) for v in (c,s))
assert cs == ss and len(cs) == 7
assert set(config['theorem_names']) == {'Trifferent.Palomar.'+n for n in cs}
assert len(re.findall(r'^  sorry$',c,re.M)) == len(cs)
# Remove comments, including nested Lean block comments, before scanning for
# explicit proof holes. Kernel auditing is still necessary.
def uncomment(t):
    out=[]; i=0; depth=0
    while i<len(t):
        if t.startswith('/-',i): depth+=1; i+=2
        elif depth and t.startswith('-/',i): depth-=1; i+=2
        elif depth: i+=1
        elif t.startswith('--',i):
            j=t.find('\n',i); i=len(t) if j<0 else j
        else: out.append(t[i]); i+=1
    assert depth==0
    return ''.join(out)
for p in files:
    if p.name=='Challenge.lean': continue
    assert not re.search(r'\b(?:sorry|admit|native_decide|sorryAx)\b|^\s*axiom\b',uncomment(p.read_text()),re.M),p
lake=tomllib.loads((root/'lakefile.toml').read_text())
assert {'TrifferentCodes','Challenge','Solution'} <= set(lake['defaultTargets'])
manifest=json.loads((root/'lake-manifest.json').read_text())
assert all(re.fullmatch(r'[0-9a-f]{40}',p['rev']) for p in manifest['packages'])
print(f'PASS: {len(files)} module source files; {len(cs)} identical theorem signatures; Challenge {len(c.splitlines())} lines; identical definition preludes; pinned manifest; no explicit proof holes outside Challenge.')
print('Static check only. Lean build, kernel axiom audit and Comparator must still run.')
