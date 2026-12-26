"""Replay the small ordinary-computation obligations in LOWER-BOUND-48.md.

Published distance/tiling theorems and human mathematical reductions are cited in that
document. This runs the finite arithmetic components; it is not a Lean proof or a
search over all 48-point sets.
"""
import subprocess,sys,time
from pathlib import Path
root=Path(__file__).resolve().parent
steps=[
 'quotient-norm-filters.py',
 'agent_max_walsh_rank.py',
 'agent_weight2_walsh_bound.py',
 'agent_rank3_maximal_walsh.py',
 'agent_rank2_threeplanes_check.py',
 'verify_18_30_partitions.py',
 'verify_18_30_projected_even.py',
 'verify_split19_qrank_cert.py',
 'audit_split19_exact.py',
]
start=time.monotonic()
for step in steps:
 p=subprocess.run([sys.executable,step],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=120)
 if p.returncode!=0:
  print('FAILED',step,p.stdout,p.stderr,sep='\n')
  raise SystemExit(p.returncode)
 print('PASS',step,flush=True)
print('All listed exact finite checks passed in',round(time.monotonic()-start,3),'seconds.')
