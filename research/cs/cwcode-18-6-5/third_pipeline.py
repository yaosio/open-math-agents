"""Consume new branch-unknown cases in immutable, checkpointed 500-case chunks.
First 1000 already verified (999 by pilot + one by deep recheck). No external access.
"""
import pathlib,time,subprocess,json,re,sys,hashlib
P=pathlib.Path.cwd();D=P/'third-chunks';D.mkdir(exist_ok=True);offset=1000
# Confirm initial work rather than assuming it: input prefix must match, counts known.
raw=(P/'branch-unknown.txt').read_text().splitlines();old=(P/'third-chunk-000-input.txt').read_text().splitlines();assert raw[:1000]==old and len(old)==1000
assert 'TOTAL 1000 refuted 999 alive 1' in (P/'third-chunk-000.log').read_text() and 'TOTAL 1 refuted 1 alive 0' in (P/'third-deep.log').read_text()
manifest=D/'manifest.jsonl'
if manifest.exists():
 for l in manifest.read_text().splitlines():
    r=json.loads(l);assert r['start']==offset and r['checked']==r['size'];offset+=r['size']
while True:
    raw=(P/'branch-unknown.txt').read_text().splitlines();done='TOTAL ' in (P/'glue-branch-full.log').read_text()
    if len(raw)-offset<500 and not done:time.sleep(2);continue
    if len(raw)<=offset:break
    batch=raw[offset:offset+500];inp=D/f'input-{offset:06}.txt';inp.write_text('\n'.join(batch)+'\n');log=D/f'log-{offset:06}.txt';t=time.monotonic()
    with log.open('w')as f:rc=subprocess.run(['nice','-n','10','./glue_third_production','1','0','1000000',str(inp)],stdout=f,stderr=subprocess.STDOUT).returncode
    s=log.read_text();m=re.search(r'TOTAL (\d+) refuted (\d+) alive (\d+) nodes (\d+) timeouts (\d+)',s)
    if not m:print('STOP candidate or unexpected exit',offset,rc,s[-400:],flush=True);break
    checked,refuted,alive,nodes,timeouts=map(int,m.groups());assert checked==len(batch)and checked==refuted+alive
    out=D/f'unknown-{offset:06}.txt';(P/'third-production-unknown.txt').replace(out);assert len(out.read_text().splitlines())==alive
    row=dict(start=offset,size=len(batch),checked=checked,refuted=refuted,alive=alive,nodes=nodes,timeouts=timeouts,seconds=round(time.monotonic()-t,3),input_sha256=hashlib.sha256(inp.read_bytes()).hexdigest());print(json.dumps(row),flush=True)
    with manifest.open('a')as f:f.write(json.dumps(row)+'\n')
    offset+=len(batch)
print('PIPELINE processed through',offset,flush=True)
