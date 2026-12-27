"""Exact certificate for the final four T projected populations and 4-cell contradiction."""
import json,ast,collections
R=json.load(open('a49-18-root6-orbits.json'))
S=R[6][0];T=[]
status={}
for l in open('a49-18-root6-spectrum-join.log'):
 if l.startswith('KEEP '):T.append(ast.literal_eval(l[5:]))
 else:
  s=l.split();status[int(s[0])]=(s[1],int(s[3]),int(s[5]))
assert set(status)==set(range(19)) and all(s[0]=='NO' for i,s in status.items()if i!=6)
assert status[6][0]=='OPEN' and status[6][2]==4 and len(T)==4
G=json.load(open('a49-18-root6-T-isomorphisms.json'))
assert set(map(int,G))==set(range(4))
for i,f in G.items():
 assert sorted(f)==list(range(32)) and all(f[a^b]==f[a]^f[b]for a in range(32)for b in range(32))
 assert {f[x]for x in S}==set(S)
 assert all(T[int(i)][f[x]]==T[0][x]for x in range(32))
n=T[0];assert n[0]==5 and set(n[1:])<={0,1}
# The six B core points sum 0, so their translated contribution in each exact
# cell XORs to 0. For each nonzero B fibre x, its singleton at x combines
# with T fibre y=g^x. If n[y]==1, precisely one projected-pair point; if
# n[y]==5, contribution B_x xor XOR of root T (five odd). Four chosen cells
# are all exactly covered, hence their XOR equations are zero.
Z=set()
for g in [10,11,12,13]:
 assert 6*n[g]+sum(n[g^x]for x in S)==16
 for x in S:
  y=g^x
  if n[y]==1:Z^={('B',x),('T',y)}
  elif n[y]==5:Z^={('B',x),('R',0)}
assert Z=={('B',2),('B',3),('B',4),('B',5)}
assert 2^3==4^5
print('PASS: exact cells 10,11,12,13 force B2+B3=B4+B5, violating Sidon.')
