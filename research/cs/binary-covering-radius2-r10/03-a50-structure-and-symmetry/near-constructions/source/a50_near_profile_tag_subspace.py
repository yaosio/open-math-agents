import json,sys,collections
profiles,log=sys.argv[1:3]
N=[list(map(int,l.split()[1:])) for l in open(profiles)]
allg=[];total=0;live=[];cap=0;g0cases=0
for l in open(log):
 if l.startswith('LIFT'):
  allg.append(tuple(map(int,l.split()[1:])));continue
 w=l.split()
 if not w or w[0]!='profile':continue
 i=int(w[1]);n=N[i]
 if w[-1]=='CAP':cap+=1;allg=[];continue
 C=collections.defaultdict(list)
 for v in allg:
  c=sum(((a-b)//2&1)<<j for j,(a,b) in enumerate(zip(n,v)))
  C[c].append(v)
 allg=[];total+=1
 if 0 in C:g0cases+=1;print(i,'ZERO',len(C),flush=True);continue
 if len(C)<15:continue
 cs=set(C);ordered=sorted(cs);nodes=0;spaces=[]
 def rec(span,base,after):
  global nodes
  nodes+=1
  if len(base)==4:spaces.append((span,base));return
  # In increasing pivot-position order, new vector's coset representative
  # is its least integer value, and exceeds every member of previous span.
  mx=max(span)
  for v in after:
   if v<=mx:continue
   coset=[v^u for u in span]
   if v!=min(coset):continue
   if not all(x in cs for x in coset):continue
   sp=span+coset
   # Candidate extensions must be compatible with all span elements.
   nxt=[w for w in after if w>max(sp) and w==min(w^u for u in sp) and all((w^u) in cs for u in sp)]
   if len(base)==3:rec(sp,base+[v],[])
   elif nxt:rec(sp,base+[v],nxt)
 rec([0],[],ordered)
 print(i,'C',len(C),'g',sum(map(len,C.values())),'nodes',nodes,'4spaces',len(spaces),flush=True)
 if spaces:live.append({'id':i,'spaces':[{'span':sp,'basis':ba} for sp,ba in spaces], 'coefficients':{str(c):vs for c,vs in C.items()}})
print('summary complete',total,'caps',cap,'zero',g0cases,'live spaces profiles',len(live),flush=True)
json.dump(live,open(log+'.subspaces.json','w'))
