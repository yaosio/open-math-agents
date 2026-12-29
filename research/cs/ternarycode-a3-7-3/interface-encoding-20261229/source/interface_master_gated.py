"""Gate boundary choices by actual occupancy and use binary signature variables."""
from pair_interface_separator import *
from pathlib import Path
base=Path('/tmp/a373-two-center-localmaster-base.cnf');txt=base.read_text().splitlines();nv=int(txt[0].split()[2]);cl=txt[1:]
rules=json.load(open('/tmp/a373-interface-master-rules.json'));G=defaultdict(list)
for a,b,q,m in rules:G[a,b].append((q,m))
mode=sys.argv[2];extra=[]
def add(*xs):extra.append(' '.join(map(str,xs))+' 0')
for (a,b),gg in G.items():
 p,u,*_=cats[a];r,v,*_=cats[b];d=sum(i!=j for i,j in zip(p,r))+(u^v).bit_count();o=u&v
 vals=[z for z in range(16) if z&o==z and d+z.bit_count()>=3];a1=D[a][0];b1=D[b][0 if a!=b else 1]
 if not vals:continue
 if mode=='gated':
  sig={}
  for z in vals:nv+=1;sig[z]=nv
  vs=list(sig.values());add(-a1,-b1,*vs)
  for x in vs:add(-x,a1);add(-x,b1)
  for x,y in combinations(vs,2):add(-x,-y)
  for q,m in gg:
   al=[x for z,x in sig.items() if m>>z&1]
   if len(al)!=len(vs):add(*[-x for x in q],*al)
 elif mode=='binary':
  bit={}
  for i in range(4):
   if o>>i&1:nv+=1;bit[i]=nv
  def forbid(z):return [x if not z>>i&1 else -x for i,x in bit.items()]
  for z in range(16):
   if z&o==z and z not in vals:add(-a1,-b1,*forbid(z))
  for q,m in gg:
   for z in vals:
    if not m>>z&1:add(*[-x for x in q],*forbid(z))
print(mode,'additional clauses',len(extra),'vars',nv,flush=True)
Path('/tmp/a373-interface-'+mode+'.cnf').write_text(f'p cnf {nv} {len(cl)+len(extra)}\n'+'\n'.join(cl+extra)+'\n')
