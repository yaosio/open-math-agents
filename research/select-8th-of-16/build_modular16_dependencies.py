"""Compile the local source dependencies of the modular proof from a
clean source archive, in import-topological order. Requires pinned
Lean 4.33.1 and matching Mathlib. All generated dependency files are
ordinary Lean modules; no native or extra axioms are used by root."""
import pathlib,subprocess,sys,re,json,time,hashlib
root=pathlib.Path.cwd();seen=set();order=[]
def walk(p):
 if p in seen:return
 seen.add(p)
 for name in re.findall(r'^import\s+(\S+)',p.read_text(),re.M):
  q=root/pathlib.Path(name.replace('.','/')).with_suffix('.lean')
  if not q.exists():q=root/'lb-compat'/pathlib.Path(name.replace('.','/')).with_suffix('.lean')
  if q.exists() and not q.name.startswith('Mod16'):walk(q)
 order.append(p)
M=json.load(open('Mod16-manifest.json'))
for a in M['modules']+[{'module':'Mod16Root'}]:
 for name in re.findall(r'^import\s+(\S+)',(root/(a['module']+'.lean')).read_text(),re.M):
  if name.startswith('Mod16'):continue
  q=root/pathlib.Path(name.replace('.','/')).with_suffix('.lean')
  if not q.exists():q=root/'lb-compat'/pathlib.Path(name.replace('.','/')).with_suffix('.lean')
  if q.exists():walk(q)
if '--list' in sys.argv:
 for p in order:print(p.relative_to(root))
 sys.exit(0)
for p in order:
 o=p.with_suffix('.olean');l=p.with_suffix('.build.log')
 if o.exists() and '--force' not in sys.argv:continue
 t=time.monotonic()
 with l.open('w')as f:rc=subprocess.run(['timeout','1500','./runlean-6000.sh','-o',str(o),str(p)],stdout=f,stderr=subprocess.STDOUT).returncode
 if rc or 'error:'in l.read_text()or 'sorryAx'in l.read_text():
  print('FAIL',p.relative_to(root),rc,l.read_text()[-1000:],flush=True);sys.exit(1)
 print('PASS',p.relative_to(root),round(time.monotonic()-t,3),flush=True)
