#!/usr/bin/env python3
"""All 23 anchor-link types; each remaining 50-block packing is an exact subproblem.
This driver is resumable by type and never treats solver timeouts as infeasible.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import json,time,sys
from anchor_link import fit
seconds=float(sys.argv[1]) if len(sys.argv)>1 else 30
R=[json.loads(l)for l in open('link-iso-reps.jsonl')]
seen={r['type'] for r in (json.loads(l)for l in open('all-links-results.jsonl')) if r.get('status')==2} if os.path.exists('all-links-results.jsonl')else set()
unseen=[i for i in range(len(R)) if not os.path.exists(f'known-type-{i}.txt')]+[i for i in range(len(R)) if os.path.exists(f'known-type-{i}.txt')]
for i in unseen:
    if i in seen:continue
    t=time.monotonic();n,rc,out=fit(R[i],16,seconds);row=dict(type=i,candidates=n,status=rc,words=len(out),seconds=time.monotonic()-t,limit=seconds);print(json.dumps(row),flush=True)
    with open('all-links-results.jsonl','a')as f:f.write(json.dumps(row)+'\n')
    if len(out)>=70:open('all-links-candidate.txt','w').write(''.join(format(b,'018b')+'\n' for b in out));break
