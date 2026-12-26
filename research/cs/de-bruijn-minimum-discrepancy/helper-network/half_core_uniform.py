from base_core_uniform import *
from core.db_symbolic_five_core import from_source
from core.db_A_pair_gadget import orbit,encode,decode
def half_base():
 n=6;src=from_source(str(Path(__file__).parent/'core'/'dbreservoir-color-fast-6-5.json'));A=orbit(6,2);B=orbit(6,3)
 c=encode([0,0,3,0,3,3]);m=5**5;F=lambda s:s%m*5+(s//m+1)%5;C=[c];a=F(c)
 while a!=c:C.append(a);a=F(a)
 Q=set(A+B+C);base=finish(n,{s:src['next'][s]for s in Q},{s:src['buffers'][s]for s in Q})
 opts={min(A):(1,4),min(B):(0,3),min(C):(0,4)}
 return base,opts
def solve():
 c,opts=half_base();m=5**5;F=lambda s:s%m*5+(s//m+1)%5;D={}
 for s,xy in opts.items():
  a=s;i=0
  while True:
   r=i%6;D[a]=tuple((j-r)%6 for j in xy);a=F(a);i+=1
   if a==s:break
 out=[]
 for ci,L in enumerate(c['cycles']):
  ans=[]
  for s in L:
   w=decode(s,6);z=c['buffers'][s]
   S=tuple((a,4 if i in D[s]else 1,(int(i in D[s]),))for i,a in enumerate(w))
   for y in range(5):
    if y==w[0]:continue
    zz=list(z);zz[(w[0]+1)%5]+=1;zz[(y+1)%5]-=1
    if tuple(zz)!=(1,)*5:continue
    T=((y,1,(0,)),)+(((w[0],3,(1,)),)if 0 in D[s]else ())+S[1:]
    if free_template(T)or might_core(T)or not audit(T,zz):continue
    ans.append((s,y,S,T,z))
  print('half',ci,'uniform forced',len(ans),ans[:1],flush=True)
  if ans:out.append((ci,ans[0]))
 json.dump(out,open('half-core-uniform.json','w'),separators=(',',':'))
if __name__=='__main__':solve()
