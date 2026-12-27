import sys,subprocess,time
r=int(sys.argv[1]);F1=int(sys.argv[2]);q=10-r;name=sys.argv[3]
for d in range(r):
 inp=f'{name}-stage{d}.in';out=f'{name}-stage{d+1}.log';err=f'{name}-stage{d+1}-summary.log';t=time.monotonic()
 with open(inp)as a,open(out,'w')as b,open(err,'w')as c:
  subprocess.run(['/tmp/a50involf2lift',str(d),'100000','0',str(q),str(F1)],stdin=a,stdout=b,stderr=c,check=True)
 H=set()
 for x in open(out):
  if not x.startswith('LIFT'):continue
  L=[tuple(map(int,p.split(':')))for p in x.split()[-1].strip(',').split(',')]
  H.add(tuple(sorted((y,min(z,z^(y&((1<<(d+1))-1))))for y,z in L)))
 print('stage',d+1,open(err).read().strip(),'dedup',len(H),'sec',round(time.monotonic()-t,3),flush=True)
 if not H:break
 with open(f'{name}-stage{d+1}.in','w')as f:
  for L in sorted(H):print(*(x for p in L for x in p),file=f)
