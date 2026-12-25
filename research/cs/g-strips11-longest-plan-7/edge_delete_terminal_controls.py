from collections import deque
import random,itertools,subprocess,os
def bfs(n,A):
 d={0:0};q=deque([0])
 while q:
  u=q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=u&~(1<<(e//2))|(e%2)<<(e//2)
    if v not in d:d[v]=d[u]+1;q.append(v)
 return d
rng=random.Random(931);count=0;exact=0;found=0
for n in (2,3,4):
 for _ in range(60):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];A=rng.sample(U,rng.randrange(3,min(12,len(U))+1))
  omitted=1<<rng.randrange(n);mask=((1<<n)-1)^omitted;g=rng.randrange(1,1<<n)&mask
  if not g:g=mask&-mask
  L=rng.randrange(1,(1<<n)-1);src=g if g.bit_count()%2==L%2 else g^omitted;dst=src^omitted;e=2*(omitted.bit_length()-1)+bool(dst&omitted)
  has_exact=False;possible=False
  for B in itertools.chain.from_iterable(itertools.combinations(A,k)for k in range(len(A)+1)):
   if not any(ee==e and src>>(p//2)&1==p%2 for p,ee in B):continue
   d=bfs(n,B);r=min(d.get(src,999),d.get(dst,999));v=d.get(dst,999)
   if r==L and v==L+1:has_exact=True
   if r>=L and v!=999 and v>=L+1:possible=True
  open('terminal-control.rules','w').write(''.join(f'{p} {e}\n'for p,e in A))
  out=subprocess.check_output(['./edge_delete_terminal',str(n),str(L),'terminal-control.rules',str(g),str(mask),'0','0'],text=True)
  yes='FOUND TERMINAL' in out
  if has_exact:assert yes,(n,A,mask,g,L,src,dst,out);exact+=1
  if yes:
   assert possible
   p=f'terminal-found-{n}-{L}-{mask}-{g}.rules';B=[tuple(map(int,l.split()))for l in open(p)]
   d=bfs(n,B);assert min(d.get(src,999),d.get(dst,999))>=L and d.get(dst,999)!=999 and d[dst]>=L+1 and set(B)<=set(A)
   assert any(ee==e and src>>(p//2)&1==p%2 for p,ee in B)
   os.unlink(p);found+=1
  else:assert 'EXHAUSTED' in out
  count+=1
print('Terminal-pair controls',count,'exact positives',exact,'valid terminal outputs',found)
