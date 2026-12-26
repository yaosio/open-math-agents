"""Adaptive inherited-color domain restriction. Exact local UNSAT gates
and unreachable nodes select neighborhoods to restore to full domains."""
import sys,json,glob,os,time
from db_reservoir_color_inherited_fast import solve
n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')))
files=sorted(glob.glob(sys.argv[5]));start=time.perf_counter()
for f in files[:int(sys.argv[6])]:
 data=json.load(open(f));expand={int(x)for x in sys.argv[7].split(',')if x};os.environ['DB_INHERIT']='only';os.environ['DB_RADIUS']='1'
 for it in range(12):
  os.environ['DB_EXPAND']=','.join(map(str,sorted(expand)));print(f,'adaptive iteration',it,'expanded targets',len(expand),flush=True)
  w,s,t=solve(n,k,r,lo,data,30000);print(s,t,'total sec',round(time.perf_counter()-start,3),flush=True)
  if w:json.dump(w,open(f'dbreservoir-color-adaptive-{n}-{k}.json','w'));exit()
  if s not in ('UNREACHABLE','LOCAL_UNSAT'):break
  new={o for o in t if o>=0}-expand
  if not new:
   if os.environ['DB_RADIUS']=='1':os.environ['DB_RADIUS']='2';continue
   break
  expand|=new
  if time.perf_counter()-start>240:break
 if time.perf_counter()-start>240:break
