import collections,json,sys
p,log,output=sys.argv[1:4]
N=[list(map(int,l.split()[1:])) for l in open(p)]
g=[];out=[];count=collections.Counter()
def find(cs,span,goal):
 if len(span)==1<<goal:return span
 mx=max(span)
 for v in sorted(cs):
  if v<=mx:continue
  co=[v^u for u in span]
  if v!=min(co) or not all(x in cs for x in co):continue
  z=find(cs,span+co,goal)
  if z:return z
 return None
for l in open(log):
 if l.startswith('LIFT'):g.append(tuple(map(int,l.split()[1:])));continue
 w=l.split();i=int(w[1]);n=N[i]
 cs={sum(((a-b)//2&1)<<j for j,(a,b) in enumerate(zip(n,v))) for v in g};g=[]
 if not cs:count[0]+=1;continue
 d=1;span=None
 for k in [4,3,2]:
  if len(cs)>=(1<<k)-1 and (span:=find(cs,[0],k)):d=k;break
 count[d]+=1;out.append(dict(id=i,rank=d,c=len(cs),span=span))
print(count)
print([x for x in out if x['rank']>=3][:20])
json.dump(out,open(output,'w'))
