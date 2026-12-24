import re
from pathlib import Path
s=Path('LargeBranchMaskGeneral.lean').read_text()
ptext=Path('pack_lean_rules.py').read_text();exec(ptext[ptext.index('arity='):ptext.index('src=open')])
ruleText=re.search(r'^def R : Rule := (.*)$',s,re.M)[1]
tag,cuts,reps,cls,picks,choices=parse(ruleText)
def arr(xs):return '#['+', '.join(map(str,xs))+']'
def ccut(c):
 m,d,u,keep,embed,z=c;return f'⟨{m},{d},{u},{arr(keep)},{arr(embed)},{arr(z)}⟩'
def cref(r):
 i,f,rev,C,c=r;return f'⟨{i},{arr(f)},{str(bool(rev)).lower()},{"none" if C is None else "some "+ccut(C)},{c}⟩'
def cchoice(a):
 tag,*args=a
 if tag=='.direct':side,R=args;return f'.direct {str(bool(side)).lower()} {cref(R)}'
 if tag=='.retained':idx,side,R=args;return f'.retained {idx} {str(bool(side)).lower()} {cref(R)}'
 assert tag=='.extra';idx,R=args;return f'.extra {idx} ⟨0,#[],false,none,0⟩'
newreps=[];newchoices=[];key={}
for (u,v),r in zip(reps,choices):
 k=tuple(sorted((cls[u],cls[v])))
 if k not in key:key[k]=len(newreps);newreps.append((u,v));newchoices.append(r)
n=len(cls);newpicks=[]
for i in range(n):
 for j in range(n):
  k=tuple(sorted((cls[i],cls[j])))
  idx=key.get(k,0);u,v=newreps[idx];flip=not(cls[i]==cls[u]and cls[j]==cls[v])
  newpicks.append(2*idx+int(flip))
ext=[None]*len(cuts)
for tag,*a in newchoices:
 if tag=='.extra':
  idx,R=a
  if ext[idx] is None:ext[idx]=R
P=parse(re.search(r'def c0 : PackedClaim := (.*)',s)[1])[3]
projected=[]
for C,c in cuts:
 m,d,u,keep,em,z=C
 projected.append(arr([sum(1<<j for j in range(m)if P[em[i]%n]>>(em[j]%n)&1)for i in range(m)]))
cover=0
for u,v in newreps:cover|=(1<<(n*cls[u]+cls[v]))|(1<<(n*cls[v]+cls[u]))
r='.classFirst '+arr([f'⟨{ccut(C)},{c}⟩'for C,c in cuts])+' '+arr([f'({x},{y})'for x,y in newreps])+' '+arr(cls)+' '+arr([cover])+' '+arr([cchoice(a)for a in newchoices])
data='⟨'+r+','+arr(projected)+','+arr(['none'if a is None else 'some '+cref(a)for a in ext])+'⟩'
s=s.replace('import LookupLedger','import CoverageLookupLedger').replace('SelectionProjection.Certificate.MaskGeneral','SelectionProjection.Certificate.CoverageGeneral')
s=re.sub(r'^def R : Rule := .*$','def R : ExtraRule := '+data,s,flags=re.M)
Path('LargeBranchCoverageGeneral.lean').write_text(s)
print('reps',len(reps),'->',len(newreps),'extra queries',sum(a[0]=='.extra'for a in newchoices),'unique extra cuts',sum(e is not None for e in ext))
