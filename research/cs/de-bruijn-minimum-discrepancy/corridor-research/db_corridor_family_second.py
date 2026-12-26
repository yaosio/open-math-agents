"""Second symbolic corridor family, orders 3r+13 (r>=0).
The existing formal block definitions A,B,C,D,E apply unchanged.
The identities here are exact list identities, distinct from a global
terminal connectivity theorem. Lean port is not yet checked."""
def blocks(r):
 Z=[0]*r
 B=Z+[0,0,3];A=[0,0]+B;D=Z+[3,2,3];C=B+[2,3];E=D+[2,3]
 return Z,A,B,C,D,E
def verify(r):
 Z,A,B,C,D,E=blocks(r)
 P=[A+A+B,A+C+B,C+C+B,C+C+D,C+E+D]
 # v2 direct edit, v3 edit first pair followed by rotation.
 pre=[A+Z+[0,0], Z+[0,0], C+C+Z, C+Z]
 cut=[len(A+B),len(C+B),len(C+B),len(C+D)]
 for i in range(4):
  x,y=P[i:i+2];j=len(pre[i])
  assert x[j:j+2]==[0,0] and x[:j]+[3,2]+x[j+2:]==y
  assert x[:2]==[0,0]
  assert [2,3]+x[2:]==y[cut[i]:]+y[:cut[i]]
 for d in P:
  assert len(d)==3*r+13 and sum(d)%5==4
  w=[-sum(d[:i+1])%5 for i in range(len(d))]
  assert {0,1,2,4}<=set(w) and w.index(2)<w.index(4)
 assert [sum(x!=0 for x in d)for d in P]==[3,5,7,9,11]
for r in range(100):verify(r)
print('exact list identities, free witnesses and distinct support counts passed r=0..99')
