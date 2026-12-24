"""Audit disjoint coverage stages, after running their exact verifiers."""
import csv
from pathlib import Path
P=Path(__file__).parent
def rows(name):return list(csv.DictReader((P/name).open()))
def key(r):return tuple(int(r[k]) for k in ('p','q','k','l'))
T={key(r) for r in rows('revisit-high-carry-data.csv')}
stages={'uniform neutral layers':{key(r) for r in rows('revisit-high-carry-repair-coverage.csv') if r['parity_extension']=='True'}}
for name in ('neutral-forest-data','alternate-base-data','amplifier-data','universal-layer-coverage','pooled-layer-data','binary-descendant-data','cyclic-binary-data','cyclic-expanded-data','upgraded-cyclic-data','powered-cycle-last'):
    rr=rows('revisit-'+name+'.csv');S={key(r) for r in rr}
    assert len(S)==len(rr)
    stages[name]=S
covered=set()
for name,S in stages.items():
    assert S<=T and not covered.intersection(S)
    covered|=S
    print(name,len(S),'cumulative',len(covered))
assert len(T)==2380 and covered==T
print('All 2,380 selected cases covered. No assertion about untested cases.')
