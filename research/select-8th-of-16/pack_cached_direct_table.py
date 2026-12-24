import re,sys
from pathlib import Path
s0=Path('pack_lean_rules.py').read_text();exec(s0[:s0.index('src=open')])
s1=Path('pack_extra_table.py').read_text();exec(s1[s1.index("arity['.opening']"):s1.index("s=Path(sys.argv[1])")])
s=Path(sys.argv[1]).read_text()
claims=[]
for m in re.finditer(r'def cblock\d+ : List ℕ := \[(.*?)\](?=\ndef|\Z)',s,re.S):
 claims.extend(int(x)for x in re.findall(r'\d+',m.group(1)))
i=0;cached=0
def transform(m):
 global i,cached
 rs=parse('['+m.group(2)+']');xs=[]
 for r in rs:
  rule,_,_=r
  if rule[0]=='.reference' and rule[1][3] is not None:
   C=rule[1][3];m0,d,u,keep,embed,z=C
   w=claims[i];n=w&31;P=[(w>>(16+16*j))&65535 for j in range(n)]
   Q=[sum(1<<j for j in range(m0)if P[embed[a]%n]>>(embed[j]%n)&1)for a in range(m0)]
   enc=[8,ref(rule[1]),pack(Q,16),m0];cached+=1
  else:enc=encodeExtra(r)
  xs.append(vals(enc));i+=1
 return 'def '+m.group(1)+' : List (List ℕ) := ['+',\n'.join(xs)+']'
s=re.sub(r'def (rblock\d+) : List ExtraRule := \[(.*?)\](?=\ndef|\Z)',transform,s,flags=re.S)
assert i==len(claims)
s=s.replace('rTree : LookupTree (List ExtraRule)','rTree : LookupTree (List (List ℕ))').replace('def R : ℕ → Option ExtraRule := treeBlockLookup','def R : ℕ → Option ExtraRule := packedCachedExtraLookup')
s=s.replace('import PackedClaimData','import PackedClaimData\nimport PackedCachedDirectData').replace('import CoverageLookupLedger','import CachedBlockCoverageLedger').replace('Certificate.CoverageGeneral','Certificate.CachedBlockCoverageGeneral')
Path(sys.argv[2]).write_text(s)
print('cached direct projections',cached,'claims',i,'bytes',len(s.encode()))
