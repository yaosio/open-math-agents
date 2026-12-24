"""Resumable kernel compilation of the individually independent Mod16
modules, each with a conservative 25-minute timeout. A successful .olean
may be imported into the final mathematical proof. Never claim an
unrun module or a full final proof. This is a local research proof,
not an LTS checker-submission workaround."""
import json,pathlib,hashlib,subprocess,time,resource,sys,re,gzip,shutil,os
root=pathlib.Path.cwd(); tempdir=pathlib.Path('/tmp/mod16-compiled'); manifest=json.load(open('Mod16-manifest.json'))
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
     elif ext=='.olean' and (tempdir/(name+'.olean')).exists():
      out.append((name+ext,sha_stream(tempdir/(name+'.olean'))))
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
def sha_stream(p,compressed=False):
 h=hashlib.sha256()
 with (gzip.open(p,'rb') if compressed else open(p,'rb')) as f:
  for z in iter(lambda:f.read(1024*1024),b''):h.update(z)
 return h.hexdigest()
def artifact_sha(name):
 o=root/(name+'.olean');g=root/(name+'.olean.gz')
 if o.exists():return sha_stream(o)
 if g.exists():return sha_stream(g,True)
 return None
def archive(name,sha):
 o=root/(name+'.olean');g=root/(name+'.olean.gz')
 if not o.exists():return
 if not g.exists():
  tmp=root/(name+'.olean.gz.tmp')
  with o.open('rb')as a,gzip.open(tmp,'wb',compresslevel=3)as b:shutil.copyfileobj(a,b)
  assert sha_stream(tmp,True)==sha
  tmp.replace(g)
 assert sha_stream(g,True)==sha
 o.unlink()
def materialize_all():
 tempdir.mkdir(exist_ok=True)
 for m in mods:
  name=m['module'];r=completed[name]
  dest=tempdir/(name+'.olean')
  if dest.exists()and sha_stream(dest)==r['olean_sha256']:continue
  src=root/(name+'.olean');gz=root/(name+'.olean.gz')
  with (src.open('rb') if src.exists() else gzip.open(gz,'rb'))as f,dest.open('wb')as g:shutil.copyfileobj(f,g)
  assert sha_stream(dest)==r['olean_sha256'],name
 print('Materialized checked modules',len(mods),sum(f.stat().st_size for f in tempdir.glob('Mod16*.olean')),'bytes',flush=True)
def check(m):
 name=m['module'];p=root/(name+'.lean');o=root/(name+'.olean');log=root/(name+'.check.log')
 contents=p.read_bytes();sh=hashlib.sha256(contents).hexdigest()
 assert sh==m['sha256'],(name,sh,m['sha256'])
 imports='\n'.join(re.findall(r'^import\s+\S+',contents.decode(),re.M))
 if imports not in cache:
  cache[imports]=hashlib.sha256(json.dumps([leanver,dependencies(imports)],sort_keys=True).encode()).hexdigest()
 fp=hashlib.sha256((sh+cache[imports]).encode()).hexdigest()
 if name in completed and completed[name]['fingerprint']==fp and completed[name]['olean_sha256']==artifact_sha(name):
  if name!='Mod16Root':archive(name,completed[name]['olean_sha256'])
  print('ALREADY_CHECKED',name,flush=True);return True
 # Don't write over another active worker's output, only one worker.
 st=time.monotonic();c0=resource.getrusage(resource.RUSAGE_CHILDREN)
 with log.open('w')as g:
  rc=subprocess.run(['timeout','1500','./runlean-modular-root.sh' if name=='Mod16Root' else './runlean-6000.sh','-o',str(o),str(p)],stdout=g,stderr=subprocess.STDOUT).returncode
 c1=resource.getrusage(resource.RUSAGE_CHILDREN);s=log.read_text()
 good=rc==0 and 'error:' not in s and 'sorryAx' not in s and o.exists() and 'depends on axioms' in s
 if good:
  # Lean emits the full module axiom set for chunkProof or root theorem.
  for line in re.findall(r'depends on axioms:\s*\[([^]]*)\]',s,re.S):
   if set(x.strip() for x in line.split(','))-{'propext','Classical.choice','Quot.sound','choice',''}:good=False
 row={'module':name,'fingerprint':fp,'passed':good,'rc':rc,'wall':round(time.monotonic()-st,3),'cpu':round(c1.ru_utime+c1.ru_stime-c0.ru_utime-c0.ru_stime,3),'maxRSSKiB':c1.ru_maxrss,'olean_bytes':o.stat().st_size if good else 0,'olean_sha256':sha_stream(o) if good else None}
 with report.open('a')as f:f.write(json.dumps(row)+'\n')
 print(json.dumps(row),flush=True)
 if good:
  completed[name]=row
  if name!='Mod16Root':archive(name,row['olean_sha256'])
 else:print(s[-1500:],flush=True)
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
 materialize_all()
 if not check({'module':'Mod16Root','sha256':manifest['rootsha256']}):sys.exit(3)
