"""Find the smallest arity of local monochromatic-edge signature rules
that already proves each abstract core unliftable. Full proper E1-coloring
signatures supplied independently, every projected forbidden bit pattern
is checked by exact coloring-incidence bitsets. Two copies cannot share
an E2 monochromatic bit. A checked UNSAT is a compact abstract proof.
"""
import sys,json,itertools as I,subprocess
from pathlib import Path
from cnf_counter import CNF
J=json.load(open(sys.argv[1]));cad,trim=sys.argv[2:4];maxk=int(sys.argv[4]);root=Path('/tmp/a373-sign-core');root.mkdir(exist_ok=True)
for i,p in enumerate(J):
 S=p['all_signatures'];n=len(p['E2']);u=(1<<len(S))-1
 M=[]
 for j in range(n):
  z=sum(1<<s for s,v in enumerate(S) if v>>j&1);M.append((u^z,z))
 C=CNF(0);V=[[C.var() for _ in range(n)] for _ in range(2)]
 for j in range(n):C.add(-V[0][j],-V[1][j])
 for k in range(1,maxk+1):
  before=len(C.C)
  for Q in I.combinations(range(n),k):
   for bits in I.product((0,1),repeat=k):
    z=u
    for j,b in zip(Q,bits):
     z&=M[j][b]
     if not z:break
    if not z:
     for row in V:C.add(*[-row[j] if b else row[j] for j,b in zip(Q,bits)])
  path=root/f'pattern{i}-k{k}.cnf';proof=path.with_suffix('.drat');C.dump(path)
  r=subprocess.run([cad,'-q','-t','5',str(path),str(proof)],stdout=subprocess.DEVNULL).returncode
  if r==20:
   a=subprocess.run([trim,str(path),str(proof)],capture_output=True,text=True,timeout=30);assert 's VERIFIED' in a.stdout
  print(i,'arity',k,'new clauses',len(C.C)-before,'status',r,flush=True)
  if r==20:break
