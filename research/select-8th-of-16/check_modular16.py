"""Resumable kernel compilation of the individually independent Mod16
modules, each with a conservative 25-minute timeout. A successful .olean
may be imported into the final mathematical proof. Never claim an
unrun module or a full final proof. This is a local research proof,
not an LTS checker-submission workaround."""
import json,pathlib,hashlib,subprocess,time,resource,sys,re
root=pathlib.Path.cwd(); manifest=json.load(open('Mod16-manifest.json'))
mods=manifest['modules']
# All local dependency files are hashed together with their already
# compiled module artifacts. Reuse only exact source/import fingerprints.
def dependencies(text):
 seen=set();out=[]
 def rec(t):
  for name in re.findall(r'^import\s+(\S+)',t,re.M):
   if name in seen:continue
   seen.add(name)
   p=root/pathlib.Path(name.replace('.','/'))
   if not p.with_suffix('.lean').exists():p=root/'lb-compat'/pathlib.Path(name.replace('.','/'))
   if p.with_suffix('.lean').exists():
    for ext in ('.lean','.olean'):
     f=p.with_suffix(ext)
     if f.exists():out.append((name+ext,hashlib.sha256(f.read_bytes()).hexdigest()))
    rec(p.with_suffix('.lean').read_text())
 rec(text)
 return out
leanver=subprocess.check_output(['./runlean-6000.sh','--version']).decode()
cache={}
report=pathlib.Path('mod16-results.jsonl')
completed={}
if report.exists():
 for l in report.read_text().splitlines():
  j=json.loads(l)
  if j['passed']:completed[j['module']]=j
def check(m):
 name=m['module'];p=root/(name+'.lean');o=root/(name+'.olean');log=root/(name+'.check.log')
 contents=p.read_bytes();sh=hashlib.sha256(contents).hexdigest()
 assert sh==m['sha256'],(name,sh,m['sha256'])
 imports='\n'.join(re.findall(r'^import\s+\S+',contents.decode(),re.M))
 if imports not in cache:
  cache[imports]=hashlib.sha256(json.dumps([leanver,dependencies(imports)],sort_keys=True).encode()).hexdigest()
 fp=hashlib.sha256((sh+cache[imports]).encode()).hexdigest()
 if name in completed and o.exists() and completed[name]['fingerprint']==fp and completed[name]['olean_sha256']==hashlib.sha256(o.read_bytes()).hexdigest():
  print('ALREADY_CHECKED',name,flush=True);return True
 # Don't write over another active worker's output, only one worker.
 st=time.monotonic();c0=resource.getrusage(resource.RUSAGE_CHILDREN)
 with log.open('w')as g:
  rc=subprocess.run(['timeout','1500','./runlean-6000.sh','-o',str(o),str(p)],stdout=g,stderr=subprocess.STDOUT).returncode
 c1=resource.getrusage(resource.RUSAGE_CHILDREN);s=log.read_text()
 good=rc==0 and 'error:' not in s and 'sorryAx' not in s and o.exists() and 'depends on axioms' in s
 if good:
  # Lean emits the full module axiom set for chunkProof or root theorem.
  for line in re.findall(r'depends on axioms:\s*\[([^]]*)\]',s,re.S):
   if set(x.strip() for x in line.split(','))-{'propext','Classical.choice','Quot.sound','choice',''}:good=False
 row={'module':name,'fingerprint':fp,'passed':good,'rc':rc,'wall':round(time.monotonic()-st,3),'cpu':round(c1.ru_utime+c1.ru_stime-c0.ru_utime-c0.ru_stime,3),'maxRSSKiB':c1.ru_maxrss,'olean_bytes':o.stat().st_size if good else 0,'olean_sha256':hashlib.sha256(o.read_bytes()).hexdigest() if good else None}
 with report.open('a')as f:f.write(json.dumps(row)+'\n')
 print(json.dumps(row),flush=True)
 if not good:print(s[-1500:],flush=True)
 return good
start=int(sys.argv[1])if len(sys.argv)>1 else 0
stop=int(sys.argv[2])if len(sys.argv)>2 else len(mods)
for m in mods[start:stop]:
 if not check(m):sys.exit(1)
if len(sys.argv)>3 and sys.argv[3]=='root':
 assert len(mods)==stop
 # Every independent module must already have been compiled.
 for m in mods:
  if not check(m):sys.exit(2)
 if not check({'module':'Mod16Root','sha256':manifest['rootsha256']}):sys.exit(3)
