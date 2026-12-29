"""Audit disjoint coverage of every canonical seven-support class by replay evidence."""
import json,collections
D=json.load(open('/tmp/a373-all-seven-syndrome-supports-corrected.json'))
target={(g['h'],r['mask']) for g in D for r in g['supports']}
sets={'nonspan':{(g['h'],r['mask']) for g in D for r in g['supports'] if r['kind']=='nonspanning'}}
for f in ['seven-slice-fast-verify','seven-nested-independent','seven-nested-last6-verify','seven-nested-alternates-verify','seven-packing-repair-slice-verify','seven-packing-repair-nested-verify']:
 S=set()
 for l in open('/tmp/a373-'+f+'.log'):
  q=l.split()
  if q and q[0].isdigit() and q[1].isdigit():S.add((int(q[0]),int(q[1])))
 sets[f]=S
targets=collections.defaultdict(set)
for l in open('/tmp/a373-seven-exceptions-verify.log'):
 f=l.split();assert f[1]=='target' and f[3]=='verified';targets[int(f[0])].add(int(f[2]))
assert all(t=={12,13} for t in targets.values())
sets['cap13-exceptions']={(0,m) for m in targets}
assert 'FINAL 55 1721' in open('/tmp/a373-seven-row34-independent.log').read()
assert sorted(open('/tmp/a373-seven-all-anchor-verify-survivors.txt').readlines())==sorted(open('/tmp/a373-seven-nested-row-survivors.txt').readlines())
sets['final-three']={(int(q[1]),int(q[2])) for l in open('/tmp/a373-seven-nested-row-survivors.txt') if (q:=l.split())}
U=set()
for k,s in sets.items():
 assert not U&s,(k,U&s);U|=s;print(k,len(s))
assert U==target,(len(U),len(target),target-U,U-target)
print('Exact disjoint coverage',len(U),'of',len(target))
