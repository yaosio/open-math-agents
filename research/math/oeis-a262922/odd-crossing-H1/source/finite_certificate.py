"""All 745 postimage states; exact multiplier at each chosen endpoint.
No extrapolation: exponent cap finite; verifies explicit inequality for each."""
from multipliers import *
from pathlib import Path
from time import monotonic
import sys,json,hashlib
E=int(sys.argv[1]) if len(sys.argv)>1 else 4096
N=1<<E
start=2048
states=[tuple(map(int,l.split())) for l in Path('gcdloop/results/merged-states.txt').read_text().splitlines()]
t=monotonic();found=0;maxlen=0;maxiter=0;cert=[];failed=[]
for R,y in states:
 C=y;S=0;D=1;i=start
 checks=0
 threshold=2*E+64
 while i<start+12*E+4096:
  g=gcd(C,i)
  if g==1:C+=i+R # S+=D does not change the residue, but matters under later D extension
  else:C//=g
  if g==1:S+=D
  else:D*=g
  i+=1
  if D.bit_length()<threshold:continue
  checks+=1
  v,b,r=minimum(S,D)
  if N*v<D:
   assert (S*b)%D==r and i<=1<<180
   cert.append((R,y,i-start,hex(b),D.bit_length(),v.bit_length(),hashlib.sha256(hex(D).encode()).hexdigest()))
   found+=1;maxlen=max(maxlen,i-start);maxiter=max(maxiter,checks);break
  threshold+=max(32,E//16)
 else:failed.append((R,y,D.bit_length(),i-start))
 if (found+len(failed))%100==0:print('covered',found,'failed',len(failed),'max prefix',maxlen,'time',round(monotonic()-t,3),flush=True)
p=Path(f'gcdloop/results/certificate-{E}.json');p.write_text(json.dumps(dict(exponent=E,certificates=cert,failed=failed),separators=(',',':')))
print('FINISHED',E,'covered',found,'failed',len(failed),'max prefix',maxlen,'max calls',maxiter,'seconds',monotonic()-t, 'bytes',p.stat().st_size,flush=True)
