"""Bounded witness hunt for short even answers to {16,40}.
Use prior Kunz solver; only test non-symmetric exceptional odd children,
ordered by actual finite genus, because every other odd move is ruled
out by the Quiet End theorem. This is not an exhaustive solution."""
import json,subprocess,re,time
from pathlib import Path
data=json.load(open('sylver/notes/prune40.json'))
out=[];start=time.monotonic()
for x in data['candidates']:
    G=x['generators'];moves=x['nonender_odd'][:10]
    if not moves:continue
    cmd=['sylver/bin/kunz_solver','--threads','1','--verify-memo','--stop-at-p','--max-states','400000','--odd-list',','.join(map(str,moves)),*map(str,G)]
    try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=22)
    except subprocess.TimeoutExpired as e:
        print(x['reply'],'timeout',flush=True);continue
    checked=[]
    for l in r.stdout.splitlines():
        m=re.fullmatch(r'move=(\d+) ([PN]) winning_move=(\w+) frobenius=(\d+) cumulative_states=(\d+)',l)
        if m:checked.append(m.groups())
    verified=r.returncode==0 and 'verified entries=' in r.stdout
    witnesses=[a for a in checked if a[1]=='P'] if verified else []
    out.append({'reply':x['reply'],'base':G,'moves':moves,'results':checked,'verified':verified,'witnesses':witnesses,'stdout':r.stdout,'stderr':r.stderr})
    print(x['reply'],'P witness',witnesses[0] if witnesses else None,'checked',len(checked),'verified',verified,flush=True)
    Path('sylver/notes/short_scan.json').write_text(json.dumps(out,indent=2))
print('elapsed',round(time.monotonic()-start,3),'s')
