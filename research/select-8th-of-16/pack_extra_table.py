import re,sys
from pathlib import Path
s0=Path('pack_lean_rules.py').read_text();exec(s0[:s0.index('src=open')])
arity['.opening']=2;arity['.key']=2
def encodeExtra(x):
 r,projected,extra=x;tag,*a=r
 if tag=='.wordKey':
  p,m,e=a;return [0,pack(p,16),m|(e<<16)]
 if tag=='.phi':
  p,l,u=a;return [1,pack(p,16),pack(l,16),len(l)|(len(u)<<17),pack(u,16)]
 if tag=='.reference':return [2,ref(a[0])]
 if tag=='.rankTwo':return [4]
 if tag=='.zero':return [5]
 if tag=='.opening':
  r,data=a;return [6,ref(r)]+[x|(y<<4)|(pack(p,4)<<8) for x,y,p in data]
 if tag=='.key':
  m,e=a;return [7,m|(e<<16)]
 assert tag=='.classFirst';cuts,reps,cls,picks,choices=a
 assert len(projected)==len(extra)==len(cuts) and len(picks)==1
 return [3,len(cuts)|(len(reps)<<8)|(pack(cls,4)<<16),pack([x|(y<<4)for x,y in reps],8),picks[0]]+   [cut(C)|(c<<245)for C,c in cuts]+[pack(P,16)for P in projected]+[(ref(r)<<1)|1 if r is not None else 0 for r in extra]+[choice(a)for a in choices]
def vals(xs):return '['+','.join(hex(x)if x>255 else str(x) for x in xs)+']'
s=Path(sys.argv[1]).read_text()
def transform(m):
 rs=parse('['+m.group(2)+']')
 return 'def '+m.group(1)+' : List (List ℕ) := ['+',\n'.join(vals(encodeExtra(r))for r in rs)+']'
s=re.sub(r'def (rblock\d+) : List ExtraRule := \[(.*?)\](?=\ndef|\Z)',transform,s,flags=re.S)
s=s.replace('rTree : LookupTree (List ExtraRule)','rTree : LookupTree (List (List ℕ))').replace('def R : ℕ → Option ExtraRule := treeBlockLookup','def R : ℕ → Option ExtraRule := packedExtraLookup')
s=s.replace('import PackedClaimData','import PackedClaimData\nimport PackedExtraData')
Path(sys.argv[2]).write_text(s)
print('bytes',len(Path(sys.argv[1]).read_bytes()),'->',len(s.encode()))
