import sys,json,subprocess,time
for R in json.load(open(sys.argv[1])):
 name=R['name'];print(name,R['profiles'],flush=True)
 for d in range(5):
  inp=f'{name}-stage{d}.in';out=f'{name}-stage{d+1}.log';err=f'{name}-stage{d+1}-summary.log';t=time.monotonic()
  with open(inp)as a,open(out,'w')as b,open(err,'w')as c:
   subprocess.run(['/tmp/a50invol5multi',str(d),'100000',str(R['m']),*map(str,R['base'])],stdin=a,stdout=b,stderr=c,check=True)
  L=[x.split()[-1].replace(':',' ').replace(',',' ') for x in open(out) if x.startswith('LIFT')]
  print('stage',d+1,open(err).read().strip(),'sec',round(time.monotonic()-t,3),flush=True)
  if not L:break
  with open(f'{name}-stage{d+1}.in','w')as f:f.write('\n'.join(L)+'\n')
