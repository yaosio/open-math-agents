"""Exact Burnside counts for goal-stabilized normalized-start graphs and
rigorous upper remaining orbit counts after the fixed-goal corridor bounds."""
exec(open('count_unrestricted_orbits.py').read().split('# Independent exact')[0])
from fractions import Fraction
import re
from pathlib import Path
def mult(p):return factorial(sum(p))//prod(d**k*factorial(k)for d,k in Counter(p).items())
def stabilizer_orbits(w):
 m=factorial(w)*factorial(7-w)
 t=sum(mult(p)*mult(q)*fix(p+q)for p in partitions(w)for q in partitions(7-w))
 assert t%m==0
 return t//m,m
L=730**14;logs=Path('controlled-corridor-quadratic.log').read_text();total=0;remaining=0
for goal,w in [(1,1),(7,3),(31,5),(127,7)]:
 O,m=stabilizer_orbits(w);f=Fraction(re.search(r'goal '+str(goal)+r' affine [0-9.]+ quadratic [0-9.]+ (\d+/\d+)',logs)[1])
 excluded=-(-(f*L).numerator//(f*L).denominator);orbit_excluded=(excluded+m-1)//m
 upper=O-orbit_excluded
 if w==7:upper=0 # independent complete all-ones refutation.
 print('goal',w,'exact orbits',O,'rigorous orbit exclusion',float(Fraction(orbit_excluded,O)),'remaining upper',upper,flush=True)
 total+=O;remaining+=upper
print('all four odd goal classes orbits',total,'remaining upper',remaining,'at most fraction',float(Fraction(remaining,total)))
