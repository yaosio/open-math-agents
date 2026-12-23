from importlib.machinery import SourceFileLoader
from pathlib import Path
from collections import deque
from math import gcd
import signal
s=SourceFileLoader('rank',str(Path(__file__).with_name('rank-two-block-search.py')) if Path(__file__).with_name('rank-two-block-search.py').exists() else 'lts-2015-dec23/rank-two-block-search.py').load_module()
# q=101 first, G_q(2)=2*3*17; receiver p stock is excluded until the last row.
# Search only the helper bank of the residual 6, disallow p and q. Fully
# funded disjoint rank-two blocks. Any nonzero p-credit mod ord_q(p)=10
# with q-credit zero steers the receiver for all a on b odd.
def val(x,p):
 k=0
 while x%p==0:x//=p;k+=1
 return k
F=6;p=17;q=101;cap=68*F*F;seen=set();todo=deque([(F,frozenset([p,q]),[])])
while todo:
 Z,used,path=todo.popleft();key=(Z,used)
 if key in seen:continue
 seen.add(key)
 if val(Z,p)%10 and Z%q:
  H=1;S=1
  for _,h,sig,_ in path:H*=h;S*=sig
  assert F*S==Z*H and F%(H//gcd(H,S))==0
  print('STEERING BANK',H,'sigma',S,'p-credit',val(S,p),'states',len(seen),'path',path);break
 for data,H,S,W in s.candidates(Z,used,1):
  if W>cap or W%q==0:continue
  todo.append((W,used|frozenset(r for r,_ in data),path+[(data,H,S,W)]))
else:print('NO q-neutral useful rank-two bank from F=6',len(seen),'states')
