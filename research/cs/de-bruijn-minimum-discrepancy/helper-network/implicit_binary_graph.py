"""Exact on-demand forward/reverse edge generation for the constant-interior
n3 binary quotient. Avoids materializing O(k³ 2^k) vertices/arcs. Path search
can store only active endpoint states and consumed labels. Python ints
allow arbitrarily large masks; no existence assertion.
"""
from agent_binary_quotient import step,build
def forward(x,k,anchor=True):
 m,a,b=x
 q=step(m,a,k)
 if q is None:return
 M,s=q;r=step(M,(b-s)%k,k)
 if r is None:return
 N,t=r
 root=((1<<(k-1))-1,0,0)
 for c in range(k):
  if step(N,(c-s-t)%k,k)is None:continue
  l=((b-a)%k)*k+(c-b)%k
  if anchor and l==0 and x!=root:continue
  yield (M,(b-s)%k,(c-s)%k),l,-s%k
def reverse(y,k,anchor=True):
 M,B,C=y
 # Check two-emission target context once; then all inverse one-step
 # transitions automatically give legal three-emission edges.
 z=step(M,B,k)
 if z is None:return
 N,t=z
 if step(N,(C-t)%k,k)is None:return
 root=((1<<(k-1))-1,0,0)
 def emit(m,a,s):
  b=(B+s)%k;c=(C+s)%k;x=(m,a,b)
  l=((b-a)%k)*k+(c-b)%k
  if not (anchor and l==0 and x!=root):return x,l,-s%k
 for a in range(1,k):
  bit=1<<(a-1)
  if M&bit:
   z=emit(M^bit,a,0)
   if z is not None:yield z
 # M's high zero run t means each s=1..t is a possible positive
 # shift amount, with predecessor forced low prefix 1^(s-1)0.
 t=(k-1)-M.bit_length()
 for s in range(1,t+1):
  z=emit((M<<s)|((1<<(s-1))-1),0,s)
  if z is not None:yield z
 if M==0:
  z=emit((1<<(k-1))-1,0,0) # all-set shift k ≡0
  if z is not None:yield z
def test(k):
 R,A,root,p=build(k);E={(R[s],R[t],l,w)for s,t,l,w in A}
 F={(s,t,l,w)for s in R for t,l,w in forward(s,k)}
 B={(s,t,l,w)for t in R for s,l,w in reverse(t,k)}
 assert E==F==B,(k,len(E),len(F),len(B),len(E-F),len(E-B))
 print(k,'EXACT implicit forward/reverse',len(R),len(E))
if __name__=='__main__':
 for k in range(4,10):test(k)
