"""Extract coordinate permutations from verified seed codeword symmetries."""
import tarfile,itertools,json
def reps(W,gs):
 P=list(itertools.combinations(range(7),2));perms=[]
 for g in gs:
  assert sorted(g)==list(range(len(W)))
  match=[]
  for i in range(7):
   z=[]
   for j in range(7):
    f={}
    for k,w in enumerate(W):
     a,b=w[i],W[g[k]][j]
     if a in f and f[a]!=b:break
     f[a]=b
    else:
     if len(f)==len(set(f.values()))==3:z.append(j)
   assert len(z)==1,z;match.append(z[0])
  assert len(set(match))==7;perms.append(match)
 seen=set();r=[]
 for a in P:
  if a in seen:continue
  orbit={a};old=set()
  while orbit!=old:
   old=set(orbit);orbit|={tuple(sorted(g[i] for i in q)) for q in old for g in perms}
  seen|=orbit;r.append(sorted(orbit))
 return perms,r
if __name__=='__main__':
 data={}
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for i in range(1,4):
   name='orbseed-'+str(i);W=[tuple(map(int,l)) for l in tar.extractfile(name+'.txt').read().decode().splitlines() if len(l)==7]
   gs=[list(map(int,l.split())) for l in tar.extractfile(name+'.sym').read().decode().splitlines()[1:]]
   p,o=reps(W,gs);print(name,'perms',len(p),'orbits',o,flush=True);data[name]=o
 json.dump(data,open('/tmp/a373-projection-coord-orbits.json','w'),indent=2)
