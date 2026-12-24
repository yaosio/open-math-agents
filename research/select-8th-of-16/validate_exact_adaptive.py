"""Check distinct complete batches locally without accumulating large
olean files. On local memory-cap failure, split the group down to
single batches, then retry at a larger memory limit. Records actual
pass/fail, wall time and child CPU time, not a full root proof."""
import sys,re,pathlib,subprocess,time,resource,json
kind,src,start,stop=sys.argv[1:];start,stop=map(int,(start,stop))
p=pathlib.Path(src);raw=p.read_text();pos=raw.index('namespace SelectionProjection.Certificate.WideGeneral.Global')
imports=raw[:pos];blocks=[x for x in re.split(r'(?=^namespace SelectionProjection\.Certificate\.WideGeneral\.Global)',raw[pos:],flags=re.M) if x.strip()]
out=pathlib.Path(f'adaptive-{kind}.jsonl'); root=pathlib.Path.cwd()
done=set()
if out.exists():
 for line in out.read_text().splitlines():
  r=json.loads(line)
  if r['pass']:done.update(range(r['start'],r['end']))
def check(a,b,large=False):
 if all(i in done for i in range(a,b)):return
 name=f'Adaptive{kind}{a:04d}to{b:04d}'+('Large'if large else '')
 f=root/(name+'.lean');log=root/(name+'.log')
 f.write_text(imports+''.join(blocks[a:b]))
 t=time.monotonic(); c0=resource.getrusage(resource.RUSAGE_CHILDREN)
 with log.open('w')as g:
  rc=subprocess.run(['./runlean-4500.sh'if large else './runlean-2500.sh',str(f)],stdout=g,stderr=subprocess.STDOUT).returncode
 c1=resource.getrusage(resource.RUSAGE_CHILDREN);ss=log.read_text()
 passed=rc==0 and 'error:'not in ss and 'sorryAx'not in ss
 r={'start':a,'end':b,'pass':passed,'rc':rc,'wall':round(time.monotonic()-t,3),'cpu':round(c1.ru_utime+c1.ru_stime-c0.ru_utime-c0.ru_stime,3),'large':large}
 with out.open('a')as g:g.write(json.dumps(r)+'\n')
 print(name,r,flush=True)
 if passed:
  done.update(range(a,b));f.unlink();return
 if b-a>1:
  mid=(a+b)//2;check(a,mid);check(mid,b)
 elif not large:check(a,b,True)
for i in range(start,min(stop,len(blocks)),2):check(i,min(i+2,stop,len(blocks)))
