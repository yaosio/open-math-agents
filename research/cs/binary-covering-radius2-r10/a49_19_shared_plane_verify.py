"""Reconstruct all rows from the shared-plane representatives and verify integer Farkas vectors."""
import json
from a49_19_shared_plane_lp import setup
H=json.load(open('a49-19-shared-plane-spectrum-keep.json'));C=json.load(open('a49-19-shared-plane-certs.json'))
assert {str(i)for i,S,c in H}==set(C)
for i,S,c in H:
 V,Q,A,b,F,f=setup(S);q,w=C[str(i)]
 assert len(q)==len(A)==len(b) and len(w)==len(F)==len(f)
 assert all(type(v)==int and v>=0 for v in q)and all(type(v)==int for v in w)
 assert all(sum(a[j]*v for a,v in zip(A,q))+sum(a[j]*v for a,v in zip(F,w))>=0 for j in range(len(A[0])))
 rhs=sum(a*v for a,v in zip(b,q))+sum(a*v for a,v in zip(f,w));assert rhs<0
 print(i,'PASS',rhs)
