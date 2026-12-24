#!/usr/bin/env python3
"""Replay unresolved original third-stage chunks with hybrid 128/512-bit exact checks."""
import pathlib,json,re,time,hashlib,subprocess
P=pathlib.Path('.');D=P/'third-deep-chunks';D.mkdir(exist_ok=True);M=D/'manifest.jsonl'
seen=set()
if M.exists():
 for l in M.read_text().splitlines():seen.add(json.loads(l)['start'])
# The first 41 residual cases are covered in one exact hybrid batch.
A=(P/'third-chunks/unknown-011000.txt').read_text()+(P/'third-chunks/unknown-011500.txt').read_text()
assert A==(P/'hybrid-41-input.txt').read_text()
assert 'TOTAL 41 refuted 41 alive 0' in (P/'third-hybrid-41.log').read_text() and not (P/'hybrid-41-unknown.txt').read_text()
seen.update([11000,11500])
while True:
 for row in [json.loads(l)for l in (P/'third-chunks/manifest.jsonl').read_text().splitlines()]:
    start=row['start'];n=row['alive']
    if not n or start in seen:continue
    inp=P/f'third-chunks/unknown-{start:06}.txt';assert len(inp.read_text().splitlines())==n
    log=D/f'log-{start:06}.txt';t=time.monotonic()
    with log.open('w')as f: rc=subprocess.run(['nice','-n','10','./glue_third_hybrid','1','0','5000000',str(inp)],stdout=f,stderr=subprocess.STDOUT).returncode
    m=re.search(r'TOTAL (\d+) refuted (\d+) alive (\d+) nodes (\d+) timeouts (\d+)',log.read_text())
    if not m:raise RuntimeError((start,rc,log.read_text()[-500:]))
    a,b,c,d,e=map(int,m.groups());assert a==n==b+c
    out=D/f'unknown-{start:06}.txt';(P/'third-hybrid-unknown.txt').replace(out);assert len(out.read_text().splitlines())==c
    r=dict(start=start,size=n,refuted=b,alive=c,nodes=d,timeouts=e,seconds=round(time.monotonic()-t,3),input_sha256=hashlib.sha256(inp.read_bytes()).hexdigest())
    with M.open('a')as f:f.write(json.dumps(r)+'\n')
    print(json.dumps(r),flush=True);seen.add(start)
 if 'PIPELINE processed through' in (P/'third-pipeline.log').read_text():break
 time.sleep(2)
print('DEEP PIPELINE finished',flush=True)
