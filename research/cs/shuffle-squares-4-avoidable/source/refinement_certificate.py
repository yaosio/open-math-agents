"""Exact finite obstruction for splitting a symbol of a fixed projected word.
Data: a list of factors and split masks. The masks induce equality
constraints on the two colors assigned to a selected base symbol."""
from collections import defaultdict
import json
from pathlib import Path
w='0'
while len(w)<48:w=''.join({'0':'012','1':'02','2':'1'}[x] for x in w)
w=w[:48]
def witnesses(w,i,j,sym,idx):
    out={}
    def f(k,q,edges,mask):
        if k==j:
            if not q:out.setdefault(tuple(sorted(edges)),mask)
            return
        if len(q)>j-k:return
        if q and w[q[0]]==w[k]:
            f(k+1,q[1:],edges+[(idx[q[0]],idx[k])] if w[k]==sym else edges,mask)
        f(k+1,q+(k,),edges,mask|(1<<(k-i)))
    f(i,(),[],0)
    return out
cert={}
for sym in '012':
    idx={j:i for i,j in enumerate(k for k,x in enumerate(w) if x==sym)}
    # fixing the first binary split bit to 0 is WLOG, global color swap
    K=len(idx); A=1<<(K-1); ALL=(1<<A)-1
    bit=[0]+[sum(1<<x for x in range(A) if x>>(i-1)&1) for i in range(1,K)]
    EQUAL={(i,j):ALL^(bit[i]^bit[j]) for i in range(K) for j in range(i+1,K)}
    covered=0; witnesses_by_edges={}
    for j in range(1,len(w)+1):
        parity=0
        for i in range(j-1,-1,-1):
            parity^=1<<int(w[i])
            if parity:continue
            for es,mask in witnesses(w,i,j,sym,idx).items():
                if es in witnesses_by_edges:continue
                cover=ALL
                for a,b in es:cover&=EQUAL[a,b]
                witnesses_by_edges[es]=(i,j,mask,cover)
                covered|=cover
        if covered==ALL:break
    print(sym,'prefix',j,'all covered',covered==ALL,'constraints',len(witnesses_by_edges),flush=True)
    if covered!=ALL:continue
    rem=ALL;selected=[]
    while rem:
        es,(i,j,mask,cover)=max(witnesses_by_edges.items(),key=lambda z:(rem&z[1][3]).bit_count())
        count=(rem&cover).bit_count();assert count
        selected.append({'i':i,'j':j,'mask':mask,'newly_covered':count})
        rem&=~cover
    cert[sym]={'prefix_length':max(x['j'] for x in selected),'witnesses':selected}
    print('cert witnesses',len(selected),flush=True)
(Path(__file__).resolve().parent.parent/'notes'/'thue-refinement-certificate.json').write_text(json.dumps({'base':w,'cases':cert},indent=2))
