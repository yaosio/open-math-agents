"""Exact automorphisms of a central link via canonical incidence graph labels.
Return verified permutations of the original 18 points fixing point 16.
"""
from collections import defaultdict

def generators(B,limit=12):
    points=[i for i in range(18)if i!=16];P=17;masks=[sum(1<<i for i,p in enumerate(points)if b>>p&1)for b in B];nb=[[]for _ in range(P+len(B))]
    for j,b in enumerate(masks):
        for i in range(P):
            if b>>i&1:nb[i].append(P+j);nb[P+j].append(i)
    best=None;orders=[]
    def walk(colors):
        nonlocal best,orders
        while True:
            keys=[(colors[i],tuple(sorted(colors[j]for j in adj)))for i,adj in enumerate(nb)];dic={k:i for i,k in enumerate(sorted(set(keys)))};new=[dic[k]for k in keys]
            if len(set(new))==len(set(colors)):colors=new;break
            colors=new
        d=defaultdict(list)
        for i in range(P):d[colors[i]].append(i)
        A=[(len(s),i,s)for i,s in d.items()if len(s)>1]
        if not A:
            order=tuple(sorted(range(P),key=lambda i:colors[i]));mp={p:i for i,p in enumerate(order)};C=tuple(sorted(sum(1<<mp[i]for i in range(P)if m>>i&1)for m in masks))
            if best is None or C<best:best=C;orders=[order]
            elif C==best:orders.append(order)
            return
        _,_,cl=min(A)
        for i in cl:
            new=colors[:];new[i]=max(new)+1;walk(new)
    walk([0]*P+[1]*len(B));rep=orders[0];G=set();S=set(B)
    for O in orders:
      p=list(range(18));p16={points[a]:points[b]for a,b in zip(rep,O)}
      for a,b in p16.items():p[a]=b
      p=tuple(p);assert len(set(p))==18 and p[16]==16 and {sum(1<<p[i]for i in range(18)if w>>i&1)for w in B}==S
      G.add(p)
    nontriv=sorted(G-{tuple(range(18))},key=lambda p:(-sum(i!=v for i,v in enumerate(p)),p))
    return len(G),nontriv[:limit]
if __name__=='__main__':
 import json,time
 R=[json.loads(l)for l in open('link-iso-reps.jsonl')]
 out=[]
 for i,b in enumerate(R):
    t=time.monotonic();n,g=generators(b);out.append(g);print(i,n,len(g),time.monotonic()-t,flush=True)
 open('link-automorphisms.json','w').write(json.dumps(out)+'\n')
