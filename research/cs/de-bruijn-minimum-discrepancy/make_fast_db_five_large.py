"""Modular radix-five certificate with block-inverse scanning and split
data sources (<512 KiB per file). All arithmetic uses Lean kernel."""
import json,sys,math
from pathlib import Path
from make_fast_db import bits
n=int(sys.argv[1]);w=json.load(open(sys.argv[2]));w=w['word']if isinstance(w,dict)else w
N=5**n;S=125;B=N//S;iw=(N-1).bit_length();assert N==len(w) and B*S==N
inv=[-1]*N;ww=w+w[:n-1]
for i in range(N):
 v=sum(ww[i+j]*5**j for j in range(n));assert inv[v]<0;inv[v]=i
p=[0]*5;lo=[0]*25;hi=[0]*25;seeds=[]
for i,x in enumerate(w):
 if i%125==0:seeds.extend(p[a]-p[0]+16 for a in range(1,5))
 for a in range(5):
  for b in range(5):
   z=p[a]-p[b];j=a*5+b;lo[j]=min(lo[j],z);hi[j]=max(hi[j],z)
 p[x]+=1
assert len(set(p))==1 and max(b-a for a,b in zip(lo,hi))<=n
name=f'FastLargeFive{n}';head=f'namespace {name}\nopen ChunkedFinite\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
datafiles=[];declarations=[]
def tree(a):
 if len(a)==1:return f'.leaf {hex(a[0])}'
 c=len(a)//2;return f'.node {c} ({tree(a[:c])}) ({tree(a[c:])})'
def split(key,a):
 # Avoid constructing huge Lean declarations in one file.
 if len(a)<2 or sum((x.bit_length()+3)//4+30 for x in a)<180000:
  val=tree(a);nm=f'{key}Part{len(datafiles)}';file=name+nm.title().replace('Part','Part')
  Path(file+'.lean').write_text('import ChunkedFinite\n'+head+f'def {nm}:Data:={val}\nend {name}\n')
  datafiles.append(file);return nm
 c=len(a)//2;u=split(key,a[:c]);v=split(key,a[c:]);return f'.node {c} ({u}) ({v})'
def chunks(xs,b):return [bits(xs[i:i+64],b)for i in range(0,len(xs),64)]
words=[sum(x*5**j for j,x in enumerate(w[i:i+S]))for i in range(0,N,S)]
for key,a in [('w',words),('inv',chunks(inv,iw)),('pd',chunks(seeds,5)),('ld',chunks([x+16 for x in lo],5))]:
 declarations.append(f'def {key}:Data:={split(key,a)}\n')
Path(name+'Data.lean').write_text(''.join('import '+f+'\n'for f in datafiles)+head+''.join(declarations)+f'end {name}\n')
Path(name+'Checks.lean').write_text(f'import {name}Data\nimport FastBalanceFive\nimport FastInverseBlockFive\n'+head+f'def inverse (i:Nat):Bool:=FastInverseBlockFive.blockInv {n} {B} {iw} w inv i\ndef balance (i:Nat):Bool:=FastBalanceFive.checkBlock {B} {n} 5 w pd ld i\nend {name}\n')
mods=[];roots={}
for fun,gran,mcount in [('inverse',8,32),('balance',4,32)]:
 for i in range(mcount):
  st=i*B//mcount;end=(i+1)*B//mcount
  if st==end:continue
  file=f'{name}{fun.capitalize()}{i}';mods.append(file)
  with open(file+'.lean','w')as f:
   f.write(f'import {name}Checks\nnamespace {name}\nopen ChunkedRange\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2000\n')
   def lem(s,t):
    nm=f'{fun}_{s}_{t}'
    if t<=gran:f.write(f'theorem {nm}:checkRange {fun} {s} {t}=true:=by decide\n')
    else:
     a=lem(s,t//2);b=lem(s+t//2,t-t//2);f.write(f'theorem {nm}:checkRange {fun} {s} {t}=true:=checkRange_split {fun} {s} {t//2} {t-t//2} {a} {b}\n')
    return nm
   nm=lem(st,end-st);roots.setdefault(fun,[]).append((st,end-st,nm));f.write(f'#print axioms {nm}\nend {name}\n')
with open(name+'Finish.lean','w')as f:
 for file in mods:f.write(f'import {file}\n')
 f.write(f'namespace {name}\nopen ChunkedRange FastWindowFive FastWindowCheckFive FastBalanceFive FastInverseBlockFive\nset_option maxHeartbeats 0\n')
 def merge(fun,a):
  if len(a)==1:return a[0]
  m=len(a)//2;s,t,p=merge(fun,a[:m]);i,j,q=merge(fun,a[m:]);assert s+t==i
  nm=f'{fun}_{s}_{t+j}';f.write(f'theorem {nm}:checkRange {fun} {s} {t+j}=true:=checkRange_split {fun} {s} {t} {j} {p} {q}\n')
  return s,t+j,nm
 a=merge('inverse',roots['inverse'])[2];b=merge('balance',roots['balance'])[2]
 f.write(f'''theorem db : N2Block.IsDeBruijn {n} 5 (letter5 w {B}) := db_of_inverse (by decide : {n}≤125) (by decide : 125*{B}=5^{n}) (inverse_of_blocks (by decide : 125*{B}=5^{n}) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 {B} {a} i))
theorem bal : ∀ s L (a b:Fin 5), N2Block.occ (letter5 w {B}) a s L≤N2Block.occ (letter5 w {B}) b s L+{n} := balance_of_blocks (by decide : 0<{B}) (fun i=>by simpa [balance] using checkRange_sound balance 0 {B} {b} i)
theorem certified : ∃ w:Nat→Fin 5,N2Block.IsDeBruijn {n} 5 w ∧ ∀ s L (a b:Fin 5),L≤5^{n} → N2Block.occ w a s L≤N2Block.occ w b s L+{n} := ⟨letter5 w {B},db,fun s L a b _=>bal s L a b⟩
#print axioms {name}.certified
end {name}
''')
Path(name+'DataModules.txt').write_text('\n'.join(datafiles)+'\n')
Path(name+'Modules.txt').write_text('\n'.join(mods)+'\n')
print('data modules',len(datafiles),'max bytes',max(Path(f+'.lean').stat().st_size for f in datafiles),'proof modules',len(mods))
