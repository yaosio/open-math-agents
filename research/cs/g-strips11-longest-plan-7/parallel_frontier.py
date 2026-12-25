#!/usr/bin/env python3
"""Work-balanced exact checkpoint scheduler. Each worker receives one
unexplored original state and runs the exact solver for a bounded node
chunk. On exhaustion remove it; on cap replace by its entire pending
subfrontier. Persist queued AND in-flight originals atomically so a
crash redoes at most the active chunks, never loses coverage.
No simultaneous run of the original frontier is permitted."""
import argparse,heapq,os,pathlib,re,signal,subprocess,tempfile,time
from frontier_screen import read,write

def score(state):return sum(r[0].bit_count()for r in state)
def main(a):
 head,states=read(a.input);n,L,g,au=head
 if os.path.exists(a.output):raise SystemExit('refuse overwrite; use a distinct new output path')
 if a.workers<1 or a.chunk<1:raise SystemExit('invalid workers/chunk')
 heap=[];seq=0;active={};visits=jobs=exhausted=0;stop=False
 def push(s):
  nonlocal seq
  heapq.heappush(heap,((-1 if a.large_first else 1)*score(s),seq,s));seq+=1
 for s in states:push(s)
 def snapshot():write(a.output,head,[x[2]for x in sorted(heap)]+[v[1]for v in active.values()])
 snapshot();t=time.monotonic()
 def request_stop(sig,frame):
  nonlocal stop
  stop=True
 signal.signal(signal.SIGTERM,request_stop);signal.signal(signal.SIGINT,request_stop)
 with tempfile.TemporaryDirectory(prefix='parallel-frontier-',dir='.')as td:
  td=pathlib.Path(td)
  while heap or active:
   if a.seconds and time.monotonic()-t>=a.seconds:stop=True
   if a.max_visits and visits>=a.max_visits:stop=True
   if stop:
    # Keep in-flight original states in the saved snapshot. A clean
    # worker exit may also replace them by its smaller checkpoint.
    for p,(job,orig,ck,fp,log)in list(active.items()):
     if p.poll()is None:p.send_signal(signal.SIGTERM)
   while not stop and heap and len(active)<a.workers:
    _,job,orig=heapq.heappop(heap);ck=td/f'{job}.ckpt';log=td/f'{job}.log'
    write(ck,head,[orig]);fp=open(log,'w')
    p=subprocess.Popen([a.exe,str(n),str(L),'full',str(g),str(a.chunk),str(au),str(ck)],stdout=fp,stderr=subprocess.STDOUT)
    active[p]=(job,orig,ck,fp,log)
   progressed=False
   for p,(job,orig,ck,fp,log)in list(active.items()):
    if p.poll()is None:continue
    progressed=True;fp.close();o=log.read_text(errors='replace')
    m=re.search(r'goal \d+ nodes (\d+)',o);v=int(m[1])if m else 0;visits+=v;jobs+=1
    if 'FOUND ' in o:
     print(o,flush=True)
     # Found an actual witness; preserve other input regions for audit.
     snapshot()
     for q,(_,_,_,f,_)in active.items():
      if q is not p and q.poll()is None:q.send_signal(signal.SIGTERM)
     for q in active:
      if q is not p:
       try:q.wait(timeout=15)
       except subprocess.TimeoutExpired:q.kill()
     return
    if p.returncode==0 and 'EXHAUSTED' in o:
     h,ps=read(ck);assert h==head and not ps;exhausted+=1;status='exact exhausted'
    elif p.returncode in (0,124) and 'UNKNOWN' in o and 'CHECKPOINT' in o:
     h,ps=read(ck);assert h==head and ps
     for s in ps:push(s)
     status=f'replaced by {len(ps)} pending'
    else:
     push(orig);status=f'worker {p.returncode}, original preserved'
     if not stop:stop=True # unexpected worker failure: do not spin
    del active[p];snapshot()
    print('job',job,status,'nodes',v,'total',visits,'queued',len(heap),'active',len(active),'elapsed',round(time.monotonic()-t,3),flush=True)
   if stop and not active:break
   if not progressed:time.sleep(.08)
 snapshot()
 print('DONE'if not heap and not active else 'UNKNOWN','jobs',jobs,'exhausted jobs',exhausted,'pending',len(heap)+len(active),'visits',visits,'seconds',time.monotonic()-t,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('output');p.add_argument('--workers',type=int,default=2);p.add_argument('--chunk',type=int,default=500000);p.add_argument('--seconds',type=float,default=0);p.add_argument('--max-visits',type=int,default=0);p.add_argument('--large-first',action='store_true');p.add_argument('--exe',default='./edge_delete_layerdp_native');main(p.parse_args())
