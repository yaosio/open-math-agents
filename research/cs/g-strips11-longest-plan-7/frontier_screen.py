#!/usr/bin/env python3
"""Fair limited-work screening of a disjoint exact checkpoint frontier.
Each original state is covered by an exhausted run or its full saved
pending subfrontier. Atomic output is written after every processed state.
Never run the same original checkpoint concurrently with this screen."""
import argparse,os,subprocess,tempfile,time,re,pathlib
def read(p):
 z=list(map(int,open(p).read().split()));head=z[:4];count=z[4];n=head[0];i=5;states=[]
 for _ in range(count):
  rows=[]
  for e in range(2*n):
   k=z[i+1];rows.append(z[i:i+2+k]);i+=2+k
  states.append(rows)
 assert i==len(z),(i,len(z))
 return head,states
def write(p,head,states):
 tmp=str(p)+'.tmp'
 with open(tmp,'w')as f:
  print(*head,len(states),file=f)
  for state in states:
   for row in state:print(*row,file=f)
 os.replace(tmp,p)
def main(a):
 head,states=read(a.input);n,L,g,allused=head
 if os.path.exists(a.output):raise SystemExit('refuse overwrite')
 # Process every original state at most once, easy/hard order is heuristic.
 order=list(range(len(states)))
 order.sort(key=lambda i:sum(row[0].bit_count()for row in states[i]))
 pending=[];exhausted=0;visits=0;t=time.monotonic()
 write(a.output,head,[states[i]for i in order])
 with tempfile.TemporaryDirectory(dir='.') as tmp:
  p=pathlib.Path(tmp)/'one.ckpt'
  for k,idx in enumerate(order):
   write(p,head,[states[idx]]);start=time.monotonic()
   try:o=subprocess.run([a.exe,str(n),str(L),'full',str(g),str(a.limit),str(allused),str(p)],capture_output=True,text=True,timeout=120)
   except subprocess.TimeoutExpired:
    pending.append(states[idx]);print('state',idx,'unexpected process cap; preserved original',flush=True)
   else:
    if 'FOUND ' in o.stdout:
     print(o.stdout,flush=True);return
    if o.returncode==0 and 'EXHAUSTED' in o.stdout:
     h,ps=read(p);assert h==head and not ps;exhausted+=1;status='exhausted'
    elif o.returncode==0 and 'UNKNOWN' in o.stdout and 'CHECKPOINT' in o.stdout:
     h,ps=read(p);assert h==head and ps;pending.extend(ps);status='pending'
    else:
     pending.append(states[idx]);status='unexpected, original preserved'
    m=re.search(r'goal \d+ nodes (\d+)',o.stdout);v=int(m[1])if m else 0;visits+=v
    print('state',idx,'status',status,'visits',v,'seconds',round(time.monotonic()-start,3),'total pending',len(pending),flush=True)
   write(a.output,head,pending+[states[i]for i in order[k+1:]])
 print('DONE original',len(states),'exhausted',exhausted,'pending',len(pending),'visits',visits,'elapsed',time.monotonic()-t,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('output');p.add_argument('--limit',type=int,default=10000);p.add_argument('--exe',default='./edge_delete_combined');main(p.parse_args())
