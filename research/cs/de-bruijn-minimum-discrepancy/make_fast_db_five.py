"""Kernel-only exact radix-five window and block-balance certificates.
Use base5 chunks of 125 letters, one integer window extraction, prefix
count difference seeds per 125-letter block; split proof into modules."""
import json,sys
from pathlib import Path
from make_fast_db import tree
n=int(sys.argv[1]);w=json.load(open(sys.argv[2]));w=w['word']if isinstance(w,dict)else w
N=5**n;S=125;B=N//S;iw=(N-1).bit_length();assert len(w)==N and B*S==N
inv=[-1]*N;ww=w+w[:n-1]
for i in range(N):
 v=sum(ww[i+j]*5**j for j in range(n));assert inv[v]<0;inv[v]=i
lo=[0]*25;hi=[0]*25;p=[0]*5;seeds=[]
for i,a in enumerate(w):
 if i%S==0:seeds.extend(p[j]-p[0]+16 for j in range(1,5))
 for j in range(5):
  for k in range(5):
   z=p[j]-p[k];e=j*5+k;lo[e]=min(lo[e],z);hi[e]=max(hi[e],z)
 p[a]+=1
assert len(set(p))==1 and max(b-a for a,b in zip(lo,hi))<=n
def bt(a):
 if len(a)==1:return '.leaf '+hex(a[0])
 c=len(a)//2;return f'.node {c} ({bt(a[:c])}) ({bt(a[c:])})'
words=[sum(x*5**j for j,x in enumerate(w[i:i+S]))for i in range(0,N,S)]
name=f'FastFive{n}'
head=f'namespace {name}\nopen ChunkedFinite\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
with open(name+'Data.lean','w')as f:
 f.write('import FastWindowCheckFive\n'+head)
 for key,val in [('w',bt(words)),('inv',tree(inv,iw)),('pd',tree(seeds,5)),('ld',tree([x+16 for x in lo],5))]:f.write(f'def {key}:Data:={val}\n')
 f.write('end '+name+'\n')
with open(name+'Checks.lean','w')as f:
 f.write(f'import {name}Data\nimport FastBalanceFive\n'+head)
 f.write(f'def inverse (i:Nat):Bool:=FastWindowCheckFive.invCheck {n} {B} {iw} w inv i\ndef balance (i:Nat):Bool:=FastBalanceFive.checkBlock {B} {n} 5 w pd ld i\nend {name}\n')
with open(name+'Bench.lean','w')as f:
 f.write(f'import {name}Checks\nnamespace {name}\nopen ChunkedRange\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2000\n theorem benchInv:checkRange inverse 0 {min(1024,N)}=true:=by decide\ntheorem benchBal:checkRange balance 0 {min(16,B)}=true:=by decide\nend {name}\n')
mods=[];roots={}
for fun,total,gran,mcount in [('inverse',N,512,16),('balance',B,8,8)]:
 bounds=[i*total//mcount for i in range(mcount+1)]
 for i in range(mcount):
  st=bounds[i];count=bounds[i+1]-st
  if not count:continue
  file=f'{name}{fun.capitalize()}{i}';mods.append(file)
  with open(file+'.lean','w')as f:
   f.write(f'import {name}Checks\nnamespace {name}\nopen ChunkedRange\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2000\n')
   def lem(s,t):
    nm=f'{fun}_{s}_{t}'
    if t<=gran:f.write(f'theorem {nm}:checkRange {fun} {s} {t}=true:=by decide\n')
    else:
     a=lem(s,t//2);b=lem(s+t//2,t-t//2);f.write(f'theorem {nm}:checkRange {fun} {s} {t}=true:=checkRange_split {fun} {s} {t//2} {t-t//2} {a} {b}\n')
    return nm
   nm=lem(st,count);roots.setdefault(fun,[]).append((st,count,nm));f.write(f'#print axioms {nm}\nend {name}\n')
with open(name+'Finish.lean','w')as f:
 for file in mods:f.write(f'import {file}\n')
 f.write(f'namespace {name}\nopen ChunkedRange FastWindowFive FastWindowCheckFive FastBalanceFive\nset_option maxHeartbeats 0\n')
 def merge(fun,a):
  if len(a)==1:return a[0]
  m=len(a)//2;s,t,p=merge(fun,a[:m]);i,j,q=merge(fun,a[m:]);assert s+t==i
  nm=f'{fun}_{s}_{t+j}';f.write(f'theorem {nm}:checkRange {fun} {s} {t+j}=true:=checkRange_split {fun} {s} {t} {j} {p} {q}\n')
  return s,t+j,nm
 a=merge('inverse',roots['inverse'])[2];b=merge('balance',roots['balance'])[2]
 f.write(f'''theorem db : N2Block.IsDeBruijn {n} 5 (letter5 w {B}) := db_of_inverse (by decide : {n}≤125) (by decide : 125*{B}=5^{n}) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 {N} {a} i)
theorem bal : ∀ s L (a b:Fin 5), N2Block.occ (letter5 w {B}) a s L≤N2Block.occ (letter5 w {B}) b s L+{n} := balance_of_blocks (by decide : 0<{B}) (fun i=>by simpa [balance] using checkRange_sound balance 0 {B} {b} i)
theorem certified : ∃ w:Nat→Fin 5,N2Block.IsDeBruijn {n} 5 w ∧ ∀ s L (a b:Fin 5),L≤5^{n} → N2Block.occ w a s L≤N2Block.occ w b s L+{n} := ⟨letter5 w {B},db,fun s L a b _=>bal s L a b⟩
#print axioms {name}.certified
end {name}
''')
Path(name+'Modules.txt').write_text('\n'.join(mods)+'\n')
