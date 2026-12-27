#!/usr/bin/env python3
"""Independent scalar zero-one verification; no search code imported."""
import sys
p=sys.argv[1]
lines=[l.strip() for l in open(p)if l.strip()and not l.lstrip().startswith('#')]
if lines[0].startswith('sort'):
 n=int(lines.pop(0).split()[1])
else:n=17
C=[tuple(map(int,l.split()))for l in lines]
assert all(0<=a<b<n for a,b in C)
bad=[]
for x in range(1<<n):
 v=[(x>>j)&1 for j in range(n)]
 for a,b in C:
  if v[a]>v[b]:v[a],v[b]=v[b],v[a]
 if any(v[j]>v[j+1]for j in range(n-1)):
  bad.append((x,sum(z<<j for j,z in enumerate(v))))
print('wires',n,'comparators',len(C),'bad',len(bad))
for a,b in bad[:32]:print('input',a,'output',b,'weight',a.bit_count(), 'bits',format(a,f'0{n}b')[::-1], 'output',format(b,f'0{n}b')[::-1])
