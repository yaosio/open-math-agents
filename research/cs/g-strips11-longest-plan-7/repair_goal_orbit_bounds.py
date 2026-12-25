from fractions import Fraction
from pathlib import Path
import re
exec(open('goal_reverse_orbits.py').read().split('# independent n=2')[0])
L=730**14
q9=Fraction(re.search(r'edge bound 9 (\d+/\d+)',Path('short-detour-multistar-count.log').read_text())[1])
q15=Fraction(re.search(r'edge bound 15 (\d+/\d+)',Path('short-detour-multistar-count.log').read_text())[1])
total=remaining=0
for w in (1,3,5,7):
 O,m,_=calc(7,w);bound=w*(q15 if w<=3 else q9);labelrem=(bound*L).numerator//(bound*L).denominator;excluded=(L-labelrem+m-1)//m;upper=O-excluded
 if w==7:upper=0
 print('weight',w,'labeled upper remaining',labelrem,'normalized orbit upper',upper,'fraction excluded',float(1-Fraction(upper,O)))
 total+=O;remaining+=upper
print('combined exact denominator',total,'upper remaining',remaining,'fraction remaining',float(Fraction(remaining,total)))
