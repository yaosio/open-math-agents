"""Independent direct extension/character-mask coverage; all parent representatives from root28 verified separately."""
import sys,glob,collections
def scan(paths):
 d={}
 for p in paths:
  for l in open(p):
   s=l.split()
   if len(s)<6 or s[0] not in ('BAD','LIVE','PASS'):continue
   key=tuple(map(int,s[1:6]));assert key not in d,(p,key)
   d[key]=s[0]
 return d
P=scan(['a50-t10-rank8-W14-r27-parent3-w10.out','a50-t10-rank8-W14-r27-parent3-w4.out','a50-t10-rank8-W14-r27-parent3-w6-first-live.out']) # add w6 BAD separately
for l in open('a50-t10-rank8-W14-r27-parent3-all.out'):
 s=l.split()
 if s[:4]==['BAD','27','6','0'] and s[4] in ['0','2']:
  k=tuple(map(int,s[1:6]));assert k not in P;P[k]='BAD'
P.update(scan(['a50-t10-rank8-W14-r27-parent3-w6-second.out']))
P.update(scan(['a50-t10-rank8-W14-r27-parent3-last.out']))
PA=scan(['a50-t10-rank8-W14-r27-parent3-w10-audit.log','a50-t10-rank8-W14-r27-parent3-w4-audit.log','a50-t10-rank8-W14-r27-parent3-w6-first-audit.log','a50-t10-rank8-W14-r27-parent3-w6-second-audit.log','a50-t10-rank8-W14-r27-parent3-last-audit.log'])
assert set(PA)=={k for k,v in P.items() if v=='BAD'}
F=scan(['a50-t10-rank8-W14-r27-final-w10.out','a50-t10-rank8-W14-r27-final-w6-first.out','a50-t10-rank8-W14-r27-final-w6-second.out','a50-t10-rank8-W14-r27-final-last.out'])
FA=scan(['a50-t10-rank8-W14-r27-final-w10-audit.log','a50-t10-rank8-W14-r27-final-w6-first-audit.log','a50-t10-rank8-W14-r27-final-w6-second-audit.log','a50-t10-rank8-W14-r27-final-last-audit.log'])
assert F.keys()==FA.keys() and set(F.values())=={'BAD'}
it=iter(map(int,open('a50-t10-rank8-twosided-max-options.in').read().split()))
n=next(it)
for r in range(n):
 gh=next(it);M=[next(it)for _ in range(8)];O={}
 for k in range(11):
  for c in range(2):
   O[k,c]=[[next(it)for j in range(8)]for i in range(next(it))]
 if r==27:break
j=2 if M[2]<=M[3] else 3;assert M[j]==4
groups=set(k[1:4]for k in P)
for w,a,b in sorted(groups):
 ps=[list(map(int,l.split()))[:3]for l in open(f'a50-t10-rank8-W14-r28-w{w}-a{a}-b{b}.out')]
 ids={k[4]for k in P if k[1:4]==(w,a,b)}
 assert ids==set(range(len(ps)))
 live=[i for i in ids if P[27,w,a,b,i]=='LIVE']
 expected={tuple(sorted(ps[i]+[x]))for i in live for x in range(256)if x not in ps[i]}
 if not live:continue
 fs=[tuple(map(int,l.split()))[:4]for l in open(f'a50-t10-rank8-W14-r27-w{w}-a{a}-b{b}.out')]
 assert len(fs)==len(set(fs)) and expected==set(fs)
 z=10-w;rel=((1<<w)-1)<<z;g=((1<<a)-1)|(((1<<b)-1)<<z)
 X=[0]
 for x in range(1,512):
  if (x&rel).bit_count()%2==0 and x not in X:X += [y^x for y in X]
 assert len(X)==256
 allowed=[{V[j] for V in O[x.bit_count(),(x&g).bit_count()%2]}for x in X]
 eligible={i for i,s in enumerate(fs) if all(sum(1-2*((p&h).bit_count()%2) for p in s) in allowed[h] for h in range(1,256))}
 assert eligible=={k[4]for k in F if k[1:4]==(w,a,b)}
 print('PASS',w,a,b,len(ps),'parents',len(live),'live',len(fs),'extensions',len(eligible),'eligible')
assert len(groups)==32 and len(P)==356054
print('PASS',len(groups),'complete cases',len(P),'parents',sum(s=='LIVE' for s in P.values()),'surviving parent orbits',len(F),'final cuts')
