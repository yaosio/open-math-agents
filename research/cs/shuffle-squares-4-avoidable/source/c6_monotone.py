"""Exact small reference check of one-direction stretches of palette16380."""
from functools import lru_cache
@lru_cache(None)
def ss(w):
    if len(w)%2 or any(w.count(c)%2 for c in '0123'):return False
    # Independent two-ended queue-set meet.
    def qset(s):
        Q={''}
        for c in s:
            Q={q+c for q in Q}|{q[1:] for q in Q if q.startswith(c)}
        return Q
    m=len(w)//2
    A=qset(w[:m]);B=qset(w[m:][::-1])
    return any(q[::-1] in A for q in B)
def extend(w,s):
    for c in s:
        w+=c
        if any(ss(w[i:]) for i in range(len(w)-2,-1,-2)):return None
    return w
F=['1'];counts=[1]
for n in range(1,28):
    c='123'[n%3]
    F=[z for w in F for s in (c,'0'+c) if (z:=extend(w,s)) is not None]
    counts.append(len(F))
assert counts==[1,2,4,8,16,28,40,50,58,65,75,72,67,67,72,76,80,74,60,48,46,46,42,26,16,12,6,0]
print('Monotone high-step populations:',counts,'maximum 27.')
# Independent generation of literal reversal macros, requiring free next loop.
F=['101'];mac=[]
for d in range(2,28):
    c='123'[(d-1)%3]
    if d>=3:mac.extend((d,w) for w in F if extend(w,c+'0'+c) is not None)
    F=[z for w in F for s in ([c] if d==2 else [c,'0'+c]) if (z:=extend(w,s)) is not None]
assert len(mac)==40
print('Macro types',len(mac))
for i,(d,w) in enumerate(mac):print('TYPE',i,d,w)
