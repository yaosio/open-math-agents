"""Find explicit Hamming isometries of residual pools using marginals.
A mapping is accepted only if the entire candidate set maps exactly.
"""
exec(open('order12_pool_lp.py').read().split('seen=set();no=0;total=0')[0])
def pool(J):
 c=[x for j in J for x in Q[j]];cov=set(x for y in c for x in B[y]);assert len(cov)==15*len(c)
 return [W[i] for i in range(2187) if not set(B[i])&cov]
def stats(A):
 singles=[Counter(w[i] for w in A) for i in range(7)]
 pairs={(i,j):Counter((w[i],w[j]) for w in A) for i in range(7) for j in range(7) if i!=j}
 return singles,pairs
def iso(A,B):
 if len(A)!=len(B):return
 sa,pa=stats(A);sb,pb=stats(B); setB=set(B)
 domain=[[(j,h) for j in range(7) for h in P if all(sa[i][a]==sb[j][h[a]] for a in range(3))] for i in range(7)]
 chosen={};used=set()
 def go():
  if len(chosen)==7:
   p=tuple(chosen[i][0] for i in range(7));h=tuple(chosen[i][1] for i in range(7))
   if {tuple(w[i] for i in range(7)) for w in B}=={tuple(h[p.index(j)][w[p.index(j)]] for j in range(7)) for w in A}:return p,h
   return
  def viable(i,j,h):
   return j not in used and all(all(pa[i,k][a,b]==pb[j,l][h[a],t[b]] for a in range(3) for b in range(3)) for k,(l,t) in chosen.items())
  opts=[(i,[(j,h) for j,h in domain[i] if viable(i,j,h)]) for i in range(7) if i not in chosen]
  i,t=min(opts,key=lambda x:len(x[1]))
  for j,h in t:
   chosen[i]=j,h;used.add(j);r=go();used.remove(j);del chosen[i]
   if r:return r
  return
 return go()
reps=[];buckets={};exact={}
def signature(A):
 sa,pa=stats(A)
 return (len(A),tuple(sorted(tuple(sorted(sa[i].values())) for i in range(7))),
 tuple(sorted(tuple(sorted(list(pa[i,j].values())+[0]*(9-len(pa[i,j])))) for i in range(7) for j in range(i))))

for line in Path(sys.argv[1]).read_text().splitlines():
 if not line.startswith('unresolved'):continue
 J=tuple(map(int,line.split(' words ')[1].strip(',').split(',')));A=pool(J);need=100-sum(len(Q[i]) for i in J)
 key=(need,signature(A)); aset=frozenset(A)
 for j in buckets.get(key,[]):
  K,B0,need0=reps[j]; r=(tuple(range(7)),tuple([tuple(range(3))]*7)) if aset==frozenset(B0) else iso(A,B0)
  if r:
   print('equivalent',J,'rep',j,'map',r,flush=True);break
 else:
  j=len(reps);reps.append((J,A,need));buckets.setdefault(key,[]).append(j)
  p=Path(f'../scratch-cache/order12-hardpool{j+(int(sys.argv[2]) if len(sys.argv)>2 else 200)}.txt');p.write_text(str(len(A))+'\n'+' '.join(str(I[w]) for w in A)+'\n')
  p=Path(f'../scratch-cache/order12-hardcore{j+(int(sys.argv[2]) if len(sys.argv)>2 else 200)}.txt');p.write_text(' '.join(str(x) for i in J for x in Q[i])+'\n')
  print('representative',j,J,'size',len(A),'need',need,flush=True)
print('TOTAL',len(reps))
