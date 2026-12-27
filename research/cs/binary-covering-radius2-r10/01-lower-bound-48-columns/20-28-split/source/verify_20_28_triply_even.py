"""Exact postprocessing of the published complete triply-even length48 code lists.

Source: Betsumiya–Munemasa, https://www.st.hirosaki-u.ac.jp/~betsumi/triply-even/
No solver; assumes published classification completeness. Optional local .gz
contains only complete dimension8/9 records from their generator matrix file.
"""
from pathlib import Path
from collections import Counter
import gzip,re
here=Path(__file__).parent
if (here/'triply-even-dims8-9.txt.gz').exists():
    source=gzip.open(here/'triply-even-dims8-9.txt.gz','rt').read()
else:
    source=(here/'triply-even-48-matrices.txt').read_text()
records=re.findall(r'<(\d+),\s*(\d+),\s*\[([^\]]*)\]>',source)
def nullbasis(rows,k):
    piv={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    out=[]
    for i in range(k):
        if i in piv:continue
        u=1<<i
        for j,a in sorted(piv.items()):
            if (a&u).bit_count()%2:u|=1<<j
        assert all((u&a).bit_count()%2==0 for a in rows)
        out.append(u)
    return out
for d,num,num_good in [(8,1910,191),(9,1960,107)]:
    n=d-1;M=1<<n
    codes=[(int(i),[int(x,16)for x in g.split(',')])for k,i,g in records if int(k)==d]
    assert sorted(i for i,g in codes)==list(range(1,num+1))
    mons=[x for x in range(1,M)if x.bit_count()<=2]
    E=[sum(1<<j for j,a in enumerate(mons)if x&a==a)for x in range(M)]
    good=survivors=0
    for ident,rows in codes:
        C={0}
        for row in rows:C|={v^row for v in C}
        assert len(C)==1<<d and (1<<48)-1 in C and all(c.bit_count()%8==0 for c in C)
        if any(c.bit_count()not in (0,16,24,32,48)for c in C):continue
        good+=1
        V={0,(1<<48)-1};basis=[]
        for row in rows:
            if row not in V:
                basis.append(row);V|={v^row for v in V}
        assert len(basis)==n
        f=Counter(sum(((r>>j)&1)<<h for h,r in enumerate(basis))for j in range(48))
        F=[sum(v*(-1)**((x&a).bit_count()%2)for a,v in f.items())for x in range(M)]
        assert F[0]==48 and set(F[1:])<={0,-16,16}
        K=sum(v!=0 for v in F[1:])
        Q=nullbasis([E[x]for x,v in enumerate(F)if v],len(mons))
        V=[0]
        for q in Q:
            ev=sum(1<<x for x,a in enumerate(E)if (a&q).bit_count()%2)
            V += [v^ev for v in V]
        W=Counter(v.bit_count()for v in V);tmax=max(W)
        mmax=(6*tmax+4*K-5*M+76)//(M//8)
        mmin=max(0,(79-K+3)//4)if d==8 else 0
        if mmax<mmin:continue
        survivors+=1
        assert d==9 and ident==69 and K==39 and tmax==192
        assert W[192]==1 and max(w for w in W if w!=192)==144
        # m>=0, energy requires tB+tT >= ceil((5M-76-4K)/3)=350.
        lower=(5*M-76-4*K+2)//3
        assert lower==350 and 192+144<lower
        # Consequently both q's are the unique weight192 element.
        # Their union then cannot be the required 216-element zero set.
        assert 192 != M-K-1
        print('rank1 final code ID69 closed by unique weight192')
    assert good==num_good and survivors==(1 if d==9 else 0)
    print('dimension',d,':',num_good,'minimum-distance profiles, all excluded')
