"""Build exact q16 survivor set by GL4 action, including independently found missing orbits."""
import json,re,itertools
Q=json.load(open('a49-B18-root8-k4-full-orbits.json'))
L=open('a49-B18-root8-k4-universal.log').read()+open('a49-B18-root8-k4-extra.log').read()
keep={int(i)for i in re.findall(r'PROFILE (\d+).*?valid [1-9]\d*',L)}
assert len(re.findall('PROFILE ',L))==len(Q)==105
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{v^c for v in S}
   for d in set(range(16))-U:
    G.append(tuple((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)^(d if i&8 else 0)for i in range(16)))
def key(vals):
 x=0
 for v in sorted(vals):x=x*16+v
 return x
D={key(g[v]for v in Q[i])for i in keep for g in G}
print('survivor classes',len(keep),'orbit members',len(D))
with open('a49-B18-root8-allowed.keys','w')as f:
 for x in sorted(D):print(x,file=f)
