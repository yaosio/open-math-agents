"""Canonical label a central link with a distinguished degree-five point.
Result records all noncommon 4-sets normalized to five triples + lone coordinate.
Autonomous gluing of two flagged links will preserve the shared 5 blocks.
"""
import itertools,collections,json,time
X=16

def markedcanon(B,y):
    points=[p for p in range(18)if p!=X];P=17;yi=points.index(y);masks=[sum(1<<i for i,p in enumerate(points)if b>>p&1)for b in B];nb=[[]for _ in range(P+len(B))]
    for j,b in enumerate(masks):
        for i in range(P):
            if b>>i&1:nb[i].append(P+j);nb[P+j].append(i)
    def dfs(colors):
        while True:
            keys=[(colors[i],tuple(sorted(colors[j]for j in adj)))for i,adj in enumerate(nb)];dic={k:i for i,k in enumerate(sorted(set(keys)))};new=[dic[k]for k in keys]
            if len(set(new))==len(set(colors)):colors=new;break
            colors=new
        d=collections.defaultdict(list)
        for i in range(P):d[colors[i]].append(i)
        amb=[(len(cl),c,cl)for c,cl in d.items()if len(cl)>1]
        if not amb:
            o=sorted(range(P),key=lambda p:colors[p]);mp={p:i for i,p in enumerate(o)};return (mp[yi],tuple(sorted(sum(1<<mp[j]for j in range(P)if b>>j&1)for b in masks)))
        _,_,cl=min(amb);out=[]
        for i in cl:
            z=colors[:];z[i]=max(z)+1;out.append(dfs(z))
        return min(out)
    colors=[0]*P+[2]*len(B);colors[yi]=1;return dfs(colors)

def normalize(B,y):
    groups=[sorted(i for i in range(18)if i not in (X,y)and b>>i&1)for b in B if b>>y&1];assert len(groups)==5 and all(len(g)==3 for g in groups)
    lone=next(iter(set(range(18))-{X,y}-set(sum(groups,[]))));p={X:16,y:17,lone:15};p.update({v:3*i+j for i,g in enumerate(groups)for j,v in enumerate(g)})
    assert len(p)==18
    rows=sorted(sum(1<<p[i]for i in range(18)if i!=X and b>>i&1)for b in B if not b>>y&1)
    assert len(rows)==15 and all(b.bit_count()==4 and all((b&(7<<(3*i))).bit_count()<=1 for i in range(5))for b in rows)
    return rows
if __name__=='__main__':
    R=[json.loads(l)for l in open('link-iso-reps.jsonl')];out=[];t=time.monotonic()
    for i,B in enumerate(R):
        d={}
        for y in range(18):
            if y==X or sum(b>>y&1 for b in B)!=5:continue
            C=markedcanon(B,y);d.setdefault(C,y)
        for y in d.values():out.append({'type':i,'neighbor':y,'rows':normalize(B,y)})
        print(i,len(d),flush=True)
    open('pair-flags.json','w').write(json.dumps(out)+'\n')
    with open('pair-flags.txt','w')as f:
        f.write(str(len(out))+'\n')
        for row in out:f.write(' '.join(map(str,[row['type'],*row['rows']]))+'\n')
    print('flags',len(out),'seconds',time.monotonic()-t,flush=True)
