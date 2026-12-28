"""Independent audit of published {16,20,46}, not a novelty claim.
Quiet End removes infinite odd tail; try only remaining exact obligations."""
from prune40 import *
import subprocess,re,time,json
G=(16,20,46);H=(8,10,23)
odd=odd_obligations(G);ev=[2*x for x in range(1,frob(H)+1) if not mem(H,x)]
w,_=index_replies(G,published_nodes());result={'root':G,'known_even':{n:w[n][0] for n in ev if n in w},'odd':[],'even':[]}
def solve(base,moves,cap,stop=False):
    if not moves:return [],''
    cmd=['sylver/bin/kunz_solver','--threads','1','--verify-memo','--max-states',str(cap),'--odd-list',','.join(map(str,moves)),*(['--stop-at-p'] if stop else []),*map(str,base)]
    try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=30)
    except subprocess.TimeoutExpired:return [],'timeout'
    a=[m.groups() for l in r.stdout.splitlines() if (m:=re.fullmatch(r'move=(\d+) ([PN]) winning_move=(\w+) frobenius=(\d+) cumulative_states=(\d+)',l))]
    if r.returncode!=0 or 'verified entries=' not in r.stdout:return [],r.stderr
    return a,r.stdout
def save():Path('sylver/notes/scan46.json').write_text(json.dumps(result,indent=2))
# Symmetric finite odd children are automatically N. Evaluate the others
# on the existing exact solver in one memoized sweep.
skip=[n for n in odd if symmetric(minimal(G+(n,)))]
tests=[n for n in odd if n not in skip]
tests.sort(key=lambda n:genus(minimal(G+(n,))))
rows,log=solve(G,tests,2000000,True)
result['odd']={'quiet_end':skip,'tested':rows,'log':log,'unresolved':[x for x in tests if str(x) not in [r[0] for r in rows]]}
save();print('odd',result['odd'],flush=True)
if any(r[1]=='P' for r in rows):print('DISPROVES published P position (requires clean independent replay)',flush=True);sys.exit()
for n in ev:
    if n in w:continue
    base=minimal(G+(n,));D=gcd(*base)
    # Only try legal odd finite children, ranked by genus.
    A=[m for m in range(3,122,2) if gcd(D,m)==1 and not symmetric(minimal(base+(m,))) and frob(minimal(base+(m,)))<=1000]
    A.sort(key=lambda m:genus(minimal(base+(m,))))
    rows,log=solve(base,A[:12],200000,True)
    p=[r for r in rows if r[1]=='P']
    result['even'].append({'move':n,'base':base,'tested':rows,'P':p,'log':log});save()
    print('even',n,'witness',p,'checked',len(rows),flush=True)
