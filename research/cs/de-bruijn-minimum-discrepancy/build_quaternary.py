"""Build local all-order quaternary proof from source, pinned Lean/Mathlib.
Run from research directory with LEAN_PATH containing Mathlib dependency libs,
and LEAN=/path/to/lean. No native_decide; root prints standard axioms."""
import pathlib,subprocess,os,sys,re
root=pathlib.Path(__file__).resolve().parent
os.chdir(root)
seen=set();order=[]
def visit(m):
    if m in seen:return
    seen.add(m);p=root/(m+'.lean')
    if not p.exists():return # installed Lean/Mathlib module
    for line in p.read_text().splitlines():
        if re.match(r'^import\s',line):
            for dep in line.split()[1:]:visit(dep)
    order.append(m)
visit('QuaternaryAllOrders')
lean=os.environ.get('LEAN','lean')
env=dict(os.environ);env['LEAN_PATH']=str(root)+(':'+env['LEAN_PATH'] if env.get('LEAN_PATH')else '')
print('local modules',len(order),flush=True)
if '--list' in sys.argv:
    for m in order:print(m)
else:
    for m in order:
        print('checking',m,flush=True)
        with open(m+'.check.log','w')as log:
            subprocess.run([lean,'-j','1','-o',m+'.olean',m+'.lean'],env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    print((root/'QuaternaryAllOrders.check.log').read_text())
