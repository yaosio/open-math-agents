import json,collections,itertools,sys
D=json.load(open('a50-mod3-seed-structured-g.json'));g=D['g'];bb=D['basis'];umap=D['map']
def parity(x):return x.bit_count()&1
def span(b):
 p=[0]
 for x in b:p += [y^x for y in p]
 return p
def basis(L):
 out=[];S={0}
 for x in sorted(L):
  if x not in S:
   out.append(x);S|={y^x for y in S}
 return out
def subs(n):
 levels=[{(0,)}]
 for d in range(1,n+1):
  nxt=set()
  for L in levels[-1]:
   S=set(L)
   for a in range(1,1<<n):
    if a not in S:nxt.add(tuple(sorted(S|{x^a for x in S})))
  levels.append(nxt)
 return levels
def cosets(L,n):
 seen=set()
 for a in range(1<<n):
  if a in seen:continue
  seen.update(x^a for x in L);yield a
def sol(eq,n):
 piv={}
 for z,v in eq:
  while z:
   j=z.bit_length()-1
   if j in piv:a,b=piv[j];z^=a;v^=b
   else:piv[j]=(z,v);break
  if not z and v:return None
 def finish(z,inhom):
  for j,(a,b) in sorted(piv.items()):
   if parity(z&a)^(b if inhom else 0):z^=1<<j
  return z
 return finish(0,1),[finish(1<<j,0)for j in range(n)if j not in piv]
S6=subs(6);S4=subs(4)
slopes={};consts={}
for y in range(1,64):
 c=g[y];t=sum((g[y+(64<<j)]^c)<<j for j in range(4))
 assert all(g[y+64*z]==(c^parity(t&z)) for z in range(16))
 slopes[y]=t;consts[y]=c
def systems(dim):
 for k in range(max(0,dim-6),min(4,dim)+1):
  p=dim-k;q=4-k
  for K in S4[k]:
   kb=basis(K);zcomp=[];Z=set(K)
   for i in range(4):
    x=1<<i
    if x not in Z:zcomp.append(x);Z|={z^x for z in Z}
   zmap=span(zcomp)
   for P in S6[p]:
    pb=basis(P);yoffsets=span(pb)
    for y0 in cosets(P,6):
     ys=[y0^a for a in yoffsets]
     assert y0!=0 or ys[0]==0
     sk={tuple(parity(slopes[y]&v)for v in kb)for y in ys if y}
     if len(sk)>1:continue
     common=next(iter(sk),tuple(0 for v in kb))
     fixed=[]
     if y0==0:
      for z0 in zmap:
       if z0==0:continue # affine flat contains character zero
       c=g[64*z0]
       if any(g[64*(z0^v)]!= (c^parity(h & sum(bit<<i for i,bit in enumerate(common)))) for h,v in enumerate(span(kb))):continue
       fixed.append((z0,c))
     else:fixed=[(None,None)]
     for z0,c0 in fixed:
      # variables: z intercept/coefficient vectors in zcomp, then output affine coefficients.
      n=(q+1)*(p+1);outstart=q*(p+1);eq=[]
      if z0 is not None:
       zz=zmap.index(z0)
       for j in range(q):eq.append((1<<j,(zz>>j)&1))
      for h,y in enumerate(ys):
       I=1|(h<<1);mask=I<<outstart
       if y:
        for i in range(p+1):
         if I>>i&1:
          for j,v in enumerate(zcomp):
           if parity(slopes[y]&v):mask^=1<<(i*q+j)
        rhs=consts[y]
       else:rhs=c0
       eq.append((mask,rhs))
      z=sol(eq,n)
      if z is not None:yield k,p,q,kb,pb,zcomp,y0,z
def main():
 dim=int(sys.argv[1]);hist=collections.Counter();num=0;total=0
 for k,p,q,kb,pb,zc,y0,(a,V) in systems(dim):
  hist[k,len(V)]+=1;num+=1;total+=1<<len(V)
 print('dim',dim,'systems',num,'total modes',total,'hist',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':main()
