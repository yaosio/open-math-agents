import json,subprocess,sys,time
from collections import Counter
ranks=list(map(int,sys.argv[1:]))
for ix in [33,34]:
 p=list(map(int,open('q5-19profile-reps.txt').read().splitlines()[ix].split()));S=p[1:20];L=[S.index(x)for x in p[20:]];H=[j for j in range(19)if j not in L]
 M=list(map(int,open(f'agent-q5-fourier19-all-{ix}.out')));pat={}
 for m in M:
  c=sum((1-(m>>j&1))<<k for k,j in enumerate(L));pat.setdefault(c,set()).add(sum((m>>j&1)<<k for k,j in enumerate(H)))
 mx={c:max(p.bit_count()for p in P)for c,P in pat.items()}
 Cnt=Counter();out=[];st=time.time();nodes=Counter()
 for z,D in enumerate(json.load(open(f'q5-19-lowimages-{ix}.json'))):
  r=D['rank'];C=D['codewords']
  if r not in ranks:continue
  if sum(((1<<(5-r))-(c==0))*mx[c]for c in C)<84:continue
  span=[0];basis=[]
  for c in C:
   if c not in span:basis.append(c);span += [x^c for x in span]
  assert len(basis)==r
  ld=[sum((a>>j&1)<<k for k,a in enumerate(basis))for j in range(7)]
  txt=[' '.join(map(str,[r]+[S[j]for j in H]+[S[j]for j in L]+ld))]
  for ch in range(1,32):
   c=span[ch&((1<<r)-1)];P=sorted(pat[c]);txt.append(' '.join(map(str,[len(P)]+P)))
  try:
   res=subprocess.run(['/tmp/agent_q5_direction_csp_nosym','2000000'],input='\n'.join(txt)+'\n',capture_output=True,text=True,timeout=30)
   if res.returncode:raise RuntimeError(res.stderr)
   Ls=res.stdout.splitlines();a=Ls[-1].split();assert a[0]=='done';flag='found'if a[1]=='1'else'cap'if a[3]=='1'else'UNSAT';nodes[r]+=int(a[5])
   Cnt[r,flag]+=1
   if flag!='UNSAT':out.append({'idx':z,'rank':r,'lowcode':C,'ld':ld,'status':flag,'output':res.stdout});print(ix,z,r,flag,a[-1],flush=True)
  except subprocess.TimeoutExpired:
   Cnt[r,'timeout']+=1;out.append({'idx':z,'rank':r,'lowcode':C,'ld':ld,'status':'timeout'});print(ix,z,r,'timeout',flush=True)
  if sum(Cnt.values())%50==0:print('progress',ix,Cnt,'nodes',nodes,'sec',time.time()-st,flush=True)
 print('FINAL',ix,Cnt,'nodes',nodes,'seconds',time.time()-st,flush=True)
 json.dump(out,open(f'q5-19-direction-batch-{ix}-'+''.join(map(str,ranks))+'.json','w'),indent=2)
