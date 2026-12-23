from importlib.machinery import SourceFileLoader
from collections import deque
from pathlib import Path
from math import gcd
import signal
s=SourceFileLoader('tight',str(Path(__file__).with_name('tight-rank-two-search.py'))).load_module()
P,Q=17,101
def v(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
def find(F,credits,limit=30000,sec=30):
 states=deque([(F,frozenset([P,Q]),[])]);seen=set();found={};cap=68*F*F
 def alarm(*args):raise TimeoutError
 signal.signal(signal.SIGALRM,alarm);signal.alarm(sec)
 try:
  while states:
   Z,U,path=states.popleft();key=(Z,U)
   if key in seen:continue
   seen.add(key);j=v(P,Z)-v(P,F)
   if j in credits and j not in found and Z%Q:
    H=S=1
    for data,h,ss,w in path:H*=h;S*=ss;assert F*S==H*w
    assert v(P,S)==j and S%Q and F%(H//gcd(H,S))==0
    found[j]=(H,S,path)
    print('FOUND',F,j,H,path,flush=True)
    if set(found)==set(credits):return found,len(seen),True
   if j>max(credits) or Z%Q==0:continue
   if len(seen)>limit:return found,len(seen),False
   for fn in [s.single,s.cyc_candidates]:
    for data,H,S,W in fn(Z,U,1):
     if W>cap or W%Q==0 or v(P,W)-v(P,F)>max(credits):continue
     states.append((W,U|frozenset(p for p,_ in data),path+[(data,H,S,W)]))
  return found,len(seen),True
 except TimeoutError:return found,len(seen),False
 finally:signal.alarm(0)
for F,js in [(108,[2]),(307*6,[1,2]),(17**3+17**2+17+1,[1,2,3])]:
 H,states,complete=find(F,js);print('stock',F,'covered',list(H),'states',states,'complete',complete,flush=True)
