"""All point extensions of surviving 3-subsets. Extra double-fibre points allowed (relaxation)."""
import sys,collections,glob
rows=collections.defaultdict(list)
for path in sys.argv[1:]:
 for l in open(path):
  s=l.split()
  if len(s)<6:continue
  t,r,w,a,b,i=s[:6]
  if t=='LIVE':rows[int(w),int(a),int(b)].append(int(i))
for (w,a,b),ids in rows.items():
 src=f'a50-t10-rank8-W14-r28-w{w}-a{a}-b{b}.out'
 P=[list(map(int,l.split()))[:3] for l in open(src)]
 sets=sorted({tuple(sorted(P[i]+[x])) for i in ids for x in range(256) if x not in P[i]})
 dst=f'a50-t10-rank8-W14-r27-w{w}-a{a}-b{b}.out'
 with open(dst,'w') as f:
  for p in sets:print(*p,1,file=f)
 print(w,a,b,len(ids),len(sets))
