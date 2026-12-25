import itertools,random,subprocess,tempfile,pathlib
R=random.Random(1435)
def dist(a,b,n):
 x=a^b;return ((x|(x>>1))&0x5555).bit_count()
def clique(W,n,d,t):
 if t==0:return True
 if len(W)<t:return False
 while len(W)>=t:
  x=W.pop()
  if clique([y for y in W if dist(x,y,n)>=d],n,d,t-1):return True
 return False
def brute(C,n,d,K,B):
 M=len(C)
 for k in range(K+1):
  for S in itertools.combinations(range(M),k):
   U=set(S)
   W=[w for w,b in B.items()if set(b)<=U]
   if clique(W,n,d,k+1):return True
 return False
counts=[0,0]
root=pathlib.Path.cwd()
with tempfile.TemporaryDirectory()as tmp:
 p=pathlib.Path(tmp)/'blockers.txt'
 for i in range(180):
  n=3 if i<120 else 4;d=2 if n==3 and i%2 else 3;N=4**n;words=list(range(N));R.shuffle(words);C=[]
  for w in words:
   if all(dist(w,z,n)>=d for z in C):C.append(w)
  if i%3==0 and C:C.pop(R.randrange(len(C)))
  K=1+i%3;B={w:tuple(j for j,c in enumerate(C)if dist(w,c,n)<d)for w in words if w not in C}
  B={w:b for w,b in B.items()if len(b)<=K};expected=brute(C,n,d,K,B)
  p.write_text(f'{n} {d} {len(C)} {K}\n'+' '.join(map(str,C))+'\n'+''.join(str(w)+' '+ ' '.join(map(str,b))+'\n'for w,b in B.items()))
  q=pathlib.Path(tmp)/'group.txt';q.write_text(f'1 {len(C)}\n'+' '.join(map(str,range(len(C))))+'\n')
  h=pathlib.Path(tmp)/'hall.txt';z=pathlib.Path(tmp)/'tail.txt'
  subprocess.run([str(root/'support_hall_filter'),str(p),str(K),str(q),str(h)],cwd=tmp,capture_output=True,text=True,check=True)
  subprocess.run([str(root/'candidate_tail_filter'),str(h),str(q),str(z)],cwd=tmp,capture_output=True,text=True,check=True)
  for prog in ('connected_blocker_capacity_index',):
   r=subprocess.run([str(root/prog),str(z),str(K),'1000000'],cwd=tmp,capture_output=True,text=True,check=True)
   got='IMPROVEMENT' in r.stdout
   assert got==expected,(i,prog,expected,r.stdout)
   if not got:assert 'EXACT' in r.stdout,r.stdout
  counts[expected]+=1
print('180 independent exhaustive controls, generic 512-bit Hall and histogram integration matches; NO',counts[0],'YES',counts[1])
