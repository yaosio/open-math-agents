#!/usr/bin/env python3
"""Independent SAT cross-checks: stratified samples from already audited third-point batches."""
import pathlib,random,subprocess,os,json,time
p=pathlib.Path('.');rng=random.Random(20261224);manifest=[json.loads(l)for l in (p/'third-chunks/manifest.jsonl').read_text().splitlines()]
cases=[]
for rec in manifest:
 if rec['alive']==0:
    rr=(p/f"third-chunks/input-{rec['start']:06}.txt").read_text().splitlines()
    cases.extend(rng.sample(rr,min(2,len(rr))))
for line in rng.sample(cases,min(16,len(cases))):
 row=list(map(int,line.split()[:3]));t=time.monotonic()
 try:
    r=subprocess.run(['nice','-n','10','python','independent_glue_check.py',*map(str,row)],timeout=45,capture_output=True,text=True,env={**os.environ,'PYTHONPATH':'/tmp/cw-sat'})
    print(json.dumps(dict(case=row,returncode=r.returncode,output=r.stdout.strip(),error=r.stderr[-300:],seconds=round(time.monotonic()-t,2))),flush=True)
    if 'true' in r.stdout:break
 except subprocess.TimeoutExpired:
    print(json.dumps(dict(case=row,verdict='unknown timeout',seconds=round(time.monotonic()-t,2))),flush=True)
