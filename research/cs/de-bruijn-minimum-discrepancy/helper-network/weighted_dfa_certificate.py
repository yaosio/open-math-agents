"""Build and independently replay finite integer lower-bound certificates.
The replay performs no shortest-path algorithm or long-word search.
"""
from weighted_dfa_safety import dist,cat,INF
from agent_square_orbit_automata import DFA
import json,sys,time
def masks(k):
 sets=[set(range(k))-{a}for a in range(k)]
 sets += [{(h+j)%k for j in range(l)}for l in range(2,k-1)for h in range(k)]
 M=set()
 for I in sets:
  for q in (-1,0):
   M.add(sum(1<<a for a in range(k)if (a+q+1)%k in I))
   M.add(sum(1<<a for a in range(k)if (a+q)%k in I))
 return sorted(M)
def generate(D):
 C={}
 for m in masks(D.k):
  P=dist(D,m);S=dist(D,m,True)
  C[str(m)]=[[None if P[s]==INF else P[s]for s in D.states],[None if S[s]==INF else S[s]for s in D.states]]
 return C
def checkpot(D,m,P,S):
 H={s:i for i,s in enumerate(D.states)}
 assert len(P)==len(S)==len(H)and P[H[D.start]]==0
 for a in D.accept:assert S[H[a]]==0
 for s,edges in D.move.items():
  for a,t in edges.items():
   w=(m>>a)&1;u,v=H[s],H[t]
   if P[u]is not None:assert P[v]is not None and P[v]<=P[u]+w
   if S[v]is not None:assert S[u]is not None and S[u]<=S[v]+w
 assert all(x is None or isinstance(x,int)and x>=0 for x in P+S)
def certify(D,C,q,I,cats):
 mp=sum(1<<a for a in range(D.k)if (a+q+1)%D.k in I)
 ms=sum(1<<a for a in range(D.k)if (a+q)%D.k in I)
 P=C[str(mp)][0];S=C[str(ms)][1]
 return min((P[i]+S[i]for i,s in enumerate(D.states)if cat(s)in cats and P[i]is not None and S[i]is not None),default=INF)
def minima(D,C,b,I):
 if b:return certify(D,C,0,I,{1})
 return min(certify(D,C,0,I,{0}),certify(D,C,-1,I,{2}))
def replay(data):
 cases=0;checks=0
 for spec in data:
  K,beta=spec['K'],spec['beta'];ds=[DFA(K,beta,'W'+str(t>>1)+str(t&1))for t in range(4)]
  for D,C in zip(ds,spec['cert']):
   assert sorted(map(int,C))==masks(K)
   for m,(P,S) in C.items():checkpot(D,int(m),P,S);checks+=2
  for q,t,b,z in spec['path']:
   D=ds[t];C=spec['cert'][t];z=[z[(a+q)%K]for a in range(K)]
   assert min(z)>=0 and sum(z)==K
   for a in range(K):assert minima(D,C,b,set(range(K))-{a})>=z[a]
   for l in range(2,K-1):
    for h in range(K):
     I={(h+j)%K for j in range(l)}
     assert minima(D,C,b,I)+sum(z[i]for i in I)>=l
   cases+=1
 print('CERTIFICATE REPLAY: local potential arrays',checks,'universal segment cases',cases)
if __name__=='__main__':
 f='weighted-dfa-safety-cert.json'
 if len(sys.argv)>1 and sys.argv[1]=='replay':replay(json.load(open(f)));sys.exit(0)
 spec=json.load(open('agent-generic-sparse-square.json'))
 for d in spec:d['cert']=[generate(DFA(d['K'],d['beta'],'W'+str(t>>1)+str(t&1)))for t in range(4)]
 json.dump(spec,open(f,'w'),separators=(',',':'))
 replay(spec)
