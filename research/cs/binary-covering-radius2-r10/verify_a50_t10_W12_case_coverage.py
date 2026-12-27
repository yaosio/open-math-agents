def read(fname):
 D={}
 for l in open(fname):
  t,r,w,i,*rest=l.split();key=tuple(map(int,(r,w,i)));assert key not in D;D[key]=t
  if t=='BAD':
   d,*B=map(int,rest);assert len(B)==d;S={0};rel=((1<<key[1])-1)<<(10-key[1])
   for x in B+[1023]:
    assert not(x&rel).bit_count()%2;S|={x^y for y in S}
   assert len(S)==1<<(d+1)
 return D
for r in (1,5):
 exp={(r,w,i)for w in (4,6,8,10)for i,l in enumerate(open(f'a50-t10-rank8-W12-smallS{r}-{w}.out'))}
 A=read(f'a50-t10-rank8-W12-smallS4-r{r}-screen3.out');B=read(f'a50-t10-rank8-W12-smallS4-r{r}-screen4.out')
 assert set(A)==exp and set(B)=={k for k,v in A.items()if v=='LIVE'}and all(v=='BAD'for v in B.values())
 print('PASS',r,len(exp),len(B))
A=read('a50-t10-rank8-W12-parent4-screen3.out')
exp={(0,w,i)for w in(4,6,8,10)for i,l in enumerate(open(f'a50-t10-rank8-W12-parent4-0-{w}.out'))};assert set(A)==exp
print('PASS parent4',len(exp),sum(v=='LIVE'for v in A.values()))
exp={(0,w,i)for w in(4,6,8,10)for i,l in enumerate(open(f'a50-t10-rank8-W12-smallS5-0-{w}.out'))}
A=read('a50-t10-rank8-W12-smallS5-screen3.out');B=read('a50-t10-rank8-W12-smallS5-screen4.out')
assert set(A)==exp and set(B)=={k for k,v in A.items()if v=='LIVE'}and all(v=='BAD'for v in B.values())
print('PASS 0',len(exp),len(B))
