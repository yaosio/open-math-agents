"""Hypothesis check for universal neutral layers (no factorization)."""
import csv,collections
from pathlib import Path
P=Path(__file__).parent
def rows(f):return list(csv.DictReader((P/f).open()))
def key(r):return tuple(int(r[k]) for k in ('p','q','k','l'))
def v(n,p):
    t=0
    while n%p==0:n//=p;t+=1
    return t
def gate(u,r):
    if u%r==1:return r
    x=u%r;k=1
    while x!=1:x=x*u%r;k+=1
    return k
def try_source(p,q,a,b,fp,e):
    if p%q in (1,q-1):return None
    B=b+1;K=v(B,p);D=B//p**K
    if pow(q,D,p)!=1:return None
    budget=K+(v(q+1,2)+v(B,2)-1 if B%2==0 else 0)
    T,Q=gate(2,p),gate(2,q)
    for L in range(1,budget+2):
        if L%Q==0:continue
        g=(1<<L)-1;j=v(g,p)
        if (a+fp+j+1)%e:return L,K,budget
    return None
prior={key(r) for r in rows('revisit-high-carry-repair-coverage.csv') if r['parity_extension']=='True'}
for f in ('neutral-forest','alternate-base','amplifier'):
    prior|={key(r) for r in rows('revisit-'+f+'-data.csv')}
out=[];new=0;counts=collections.Counter()
for r in rows('revisit-high-carry-data.csv'):
    p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
    A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
    if A or B:
        counts['already' if key(r) in prior else 'new']+=1
        if key(r) not in prior:out.append((p,q,k,l,'q->p' if A else 'p->q',*(A or B)))
print(counts,'remaining',2380-len(prior)-counts['new'])
with (P/'revisit-universal-layer-coverage.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['p','q','k','l','direction','binary_length','layer_count','budget']);w.writerows(out)
