import json,sys,struct,itertools,subprocess,tempfile
from db_reservoir_domains_fast import comps
def complete(path):
 data=json.load(open(path));n=data['n'];k=5;m=5**(n-1);L=5**n
 B=list(comps(5,5));ix={z:i for i,z in enumerate(B)}
 Z={ix[tuple(1+(a==0)-(a==d)for a in range(5))]for d in range(5)}
 shift=[]
 for z in B:
  for a,b in itertools.product(range(5),repeat=2):
   t=list(z);t[a]+=1;t[b]-=1;shift.append(ix[tuple(t)]if t[b]>=0 else -1)
 d=data['core'];core=[(int(s),t,ix[tuple(d['buffers'][s])])for s,t in d['next'].items()]
 ordinary=[(s,ix[tuple(z)])for s,z in data['ordinary']]
 vals=[n,m,L,len(B),len(core),len(ordinary),len(data['swaps'])]+shift+[int(i in Z)for i in range(len(B))]
 for row in [core,ordinary,data['swaps']]:
  for x in row:vals.extend(x)
 with tempfile.TemporaryDirectory()as tmp:
  f=tmp+'/input';open(f,'wb').write(struct.pack('<'+'i'*len(vals),*vals))
  subprocess.run(['./db_sparse_complete',f,f'dbterminal-sparse-{n}-5-word.5trit'],check=True)
if __name__=='__main__':complete(sys.argv[1])
