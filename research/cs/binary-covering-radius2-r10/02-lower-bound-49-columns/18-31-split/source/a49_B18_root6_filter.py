import itertools,re,json
R=json.load(open('a49-18-root7-orbits.json'))
L=open('a49-18-root7-spectrum.log').read()
good={int(i)for i in re.findall(r'PROFILE (\d+) cent \d+.*?valid [1-9]\d*',L)}
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{x^c for x in S}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
def key(V):
 x=0
 for v in sorted(V):x=16*x+v
 return x
D={key(g[v]for v in R[i])for i in good for g in G}
print(len(good),'allowed shapes',len(D),'labelled profiles')
with open('a49-18-root7-allowed.keys','w')as f:
 for x in sorted(D):print(x,file=f)
