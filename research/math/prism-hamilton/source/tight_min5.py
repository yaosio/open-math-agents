"""Bounded targeted diagnostic for dual minimum-degree-five cubic planar graphs.
Requires locally compiled plantri58 at /tmp/plantri58. Budget is per order.
"""
from tight_family import near_tight
import subprocess,time,collections,json,sys
F=[]
for n in map(int,sys.argv[1:] or [20,24,26,28,30,32,34,36,38]):
    S=collections.Counter();t=time.monotonic();p=subprocess.Popen(['/tmp/plantri58','-d','-a','-m5',str(n//2+2)],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
    for line in p.stdout:
        _,s=line.rstrip(b'\r\n').split(b' ',1);G=[(i,v-97) for i,row in enumerate(s.split(b',')) for v in row if i<v-97]
        w=near_tight(G,S);S['graphs']+=1
        if w is None:S['failed']+=1;F.append((n,G));print('FAILED',n,S['graphs'],flush=True)
        if time.monotonic()-t>30:p.terminate();S['bounded_stop']=1;break
    p.wait();print(n,S,'sec',time.monotonic()-t,flush=True)
json.dump(F,open('prism-hamilton/notes/tight-min5-failures.json','w'))
