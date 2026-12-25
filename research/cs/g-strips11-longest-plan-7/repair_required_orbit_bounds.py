from fractions import Fraction
from pathlib import Path
import re
exec(open('goal_reverse_orbits.py').read().split('# independent n=2')[0])
b={int(w):Fraction(q)for w,q in re.findall(r'goal (\d+) .*? final remaining upper [0-9.e-]+ (\d+/\d+)',Path('short-detour-required-twoorders.log').read_text())}
L=730**14;total=remaining=0
for w in (1,3,5,7):
 O,m,_=calc(7,w)
 if w==7:upper=0
 else:
  q=b[w];lr=(q*L).numerator//(q*L).denominator;excluded=(L-lr+m-1)//m;upper=O-excluded
  print('goal',w,'labeled remainder bound',float(q),'exact',q,'orbit remainder',upper)
 total+=O;remaining+=upper
print('all odd classes exact orbit denominator',total,'remaining upper',remaining,'fraction',float(Fraction(remaining,total)),'excluded',float(1-Fraction(remaining,total)))
