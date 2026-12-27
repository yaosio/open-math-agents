import json,ast,collections
S=json.load(open('a49-18-root6-orbits.json'))[6][0];T=next(ast.literal_eval(l[5:])for l in open('a49-18-root6-spectrum-join.log')if l.startswith('KEEP'))
H=[i for i,x in enumerate(T)if x==0];Q=[i for i,x in enumerate(T)if x==1]
names=[('B',i)for i in S]+[('T',i)for i in Q]+[('R',0)]
idx={v:i for i,v in enumerate(names)}
def bit(x):return 1<<idx[x]
def xor(A):
 z=0
 for x in A:z^=x
 return z
rows=[];E=[];terms=[]
for g in range(32):
 a=6*T[g]+sum(T[g^x]for x in S);E.append(a-16)
 if a==16:
  V=[]
  for x in S:
   y=g^x
   if T[y]==1:V.append(bit(('B',x))^bit(('T',y)))
   elif T[y]==5:V.append(bit(('B',x))^bit(('R',0)))
  rows.append(xor(V));terms.append((g,V))
# T normalization, B shear normalization (basis labels already present 1,2,4,8,16)
rows.append(xor(bit(('T',i))for i in Q)^bit(('R',0)))
for i in (1,2,4,8,16):rows.append(bit(('B',i)))
# B core XOR 0, actual B centroid projects 1 and unrestricted internal as a vector.
base={}
for x in rows:
 while x:
  k=x.bit_length()-1
  if k not in base:base[k]=x;break
  x^=base[k]
free=[i for i in range(len(names))if i not in base]
F={}
for i in range(len(names)):
 x=1<<i;y=0
 while x:
  k=x.bit_length()-1
  if k in base:x^=base[k]
  else:x^=1<<k;y^=1<<free.index(k)
 F[names[i]]=y
print('variables',len(names),'equations',len(rows),'rank',len(base),'free',len(free),'assignment count',16**len(free))
print('free variables',[names[i]for i in free])
print('forms',F)
json.dump({'S':S,'T':T,'E':E,'forms':[[list(k),v]for k,v in F.items()]},open('a49-18-core6-linear.json','w'))
