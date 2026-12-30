"""Replay every pairwise mixed distance-count dual exactly; no solver."""
from pathlib import Path
from fractions import Fraction
import sys,numpy as np,json
exec(open('hole_radial_joint_moments.py').read().split('# Column generation:')[0])
kind='low' if '--low' in sys.argv else 'all'
for path in sorted(Path('../scratch-cache').glob(f'hole-radial-joint-dual-{kind}-*.json')):
 r=json.loads(path.read_text());y=np.array(r['y'],dtype=np.int64);v=np.array(r['v'],dtype=np.int64);scale=int(r['scale']);d=np.array(r['direction'],dtype=np.int64)
 assert np.all(v<=0) and len(d)==5
 cap=sum(abs(int(a))*int(np.max(np.abs(row))) for a,row in zip(y,AA))+sum(abs(int(a))*int(np.max(np.abs(row))) for a,row in zip(v,UU))
 assert cap<2**63
 coeff=y@AA+v@UU;target=np.zeros(5+N,dtype=np.int64);target[:5]=d*scale;assert np.all(coeff<=target)
 val=Fraction(sum(int(a)*int(b) for a,b in zip(y,BB))+sum(int(a)*int(b) for a,b in zip(v,VV)),scale)
 assert val==Fraction(r['bound'])
 print('VERIFIED',*d,'bound',str(val))
