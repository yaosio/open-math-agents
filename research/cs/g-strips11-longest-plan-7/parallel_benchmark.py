"""Same-work parallel calibration. Each selected original state receives
the identical node limit in each run; compare exact output checkpoint SHA.
Do not use these copies as production coverage."""
import argparse,concurrent.futures,hashlib,pathlib,resource,subprocess,tempfile,time
from frontier_screen import read,write
def main(a):
 head,states=read(a.input);n,L,g,au=head
 order=sorted(range(len(states)),key=lambda i:sum(row[0].bit_count()for row in states[i]),reverse=True)[:a.jobs]
 previous=None
 with tempfile.TemporaryDirectory(prefix='parallel-bench-',dir='.')as td:
  for workers in a.workers:
   def run(idx):
    ck=pathlib.Path(td)/f'job-{workers}-{idx}.ckpt';write(ck,head,[states[idx]])
    o=subprocess.check_output([a.exe,str(n),str(L),'full',str(g),str(a.chunk),str(au),str(ck)],text=True)
    if 'FOUND 'in o:print(o,flush=True)
    return idx,hashlib.sha256(ck.read_bytes()).hexdigest(),o
   start=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
   with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as pool:results=list(pool.map(run,order))
   after=resource.getrusage(resource.RUSAGE_CHILDREN);dt=time.monotonic()-start
   dig=[(i,h)for i,h,_ in results]
   if previous is not None:assert previous==dig,'checkpoint mismatch'
   previous=dig
   print('workers',workers,'jobs',len(order),'node cap per job',a.chunk,'wall',round(dt,3),'user CPU',round(after.ru_utime-before.ru_utime,3),'system CPU',round(after.ru_stime-before.ru_stime,3),'output hash',hashlib.sha256(str(dig).encode()).hexdigest(),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--jobs',type=int,default=4);p.add_argument('--chunk',type=int,default=100000);p.add_argument('--workers',type=int,nargs='+',default=[1,2]);p.add_argument('--exe',default='./edge_delete_reuselabels');main(p.parse_args())
