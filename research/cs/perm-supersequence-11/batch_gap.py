"""Batch exact two-symbol projection families, canonical relabel/reverse."""
from pathlib import Path
import sys,json,time,itertools,concurrent.futures,os
from two_insert_gap import solve
from single_insert import dp
def canon(w):
 d={};return tuple(d.setdefault(x,len(d))for x in w)
def key(w):return min(canon(w),canon(w[::-1]))
def job(q):
 src,a,b,target,budget=q;s=list(map(int,Path(src).read_text().split()))
 r,W,info=solve(s,a,b,target,budget)
 return dict(src=src,a=a,b=b,target=target,result=r,info=info,word=W)
if __name__=='__main__':
 budget=int(sys.argv[1]);target=int(sys.argv[2]);workers=int(sys.argv[3]);paths=sys.argv[4:];seen={};prior={}
 for f in Path('.').glob('batch-*.jsonl'):
  for line in f.read_text().splitlines():
   try:
    q=json.loads(line);s=list(map(int,Path(q['src']).read_text().split()));K=key([v for v in s if v not in(q['a'],q['b'])])
    if q['result'] is False and q['target']>=target:prior[K]=q
   except Exception:pass
 for src in paths:
  w=list(map(int,Path(src).read_text().split()))
  for a,b in ([tuple(map(int,os.environ["PAIR"].split(",")))] if "PAIR"in os.environ else itertools.combinations(sorted(set(w)),2)):
   K=key([v for v in w if v not in(a,b)])
   if K not in prior:seen.setdefault(K,(src,a,b,target,budget))
 jobs=sorted(seen.values(),key=lambda q:(-sum(v in(q[1],q[2])for v in list(map(int,Path(q[0]).read_text().split()))),q[0],q[1],q[2]))
 print('families',len(seen),'previous exact skipped',len(prior),flush=True)
 st=time.monotonic();counts={};out=Path('batch-'+str(int(time.time()))+'.jsonl')
 with concurrent.futures.ProcessPoolExecutor(max_workers=workers)as ex:
  # bounded queue, no thousands of outstanding tasks
  pending={};it=iter(jobs)
  for _ in range(workers):
   q=next(it,None)
   if q:pending[ex.submit(job,q)]=q
  while pending:
   done,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
   for fut in done:
    q=pending.pop(fut);r=fut.result();counts[str(r['result'])]=counts.get(str(r['result']),0)+1
    with out.open('a')as f:f.write(json.dumps(r)+'\n')
    if r['word']:
     W=r['word'];print('FOUND',r['src'],r['a'],r['b'],len(W),flush=True);Path('answer-batch-gap.txt').write_text(' '.join(map(str,W))+'\n');raise SystemExit
    if sum(counts.values())%5==0:print('progress',counts,'seconds',time.monotonic()-st,flush=True)
    q=next(it,None)
    if q:pending[ex.submit(job,q)]=q
 print('END',counts,'seconds',time.monotonic()-st,flush=True)
