"""Extract graph incidence data from Figure 7, Goedgebeur et al. preprint PDF.
The vector figure is on physical page 10; lower content is Figure 8, omitted.
No visual-image reconstruction or graph guessing is needed: vertices are filled circles,
and the 405 edges are line endpoints nearest their two distinct circles."""
import fitz,math,itertools,collections,json,pathlib,sys
pdf=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else 'p3/prior-work/minleaf.pdf')
p=fitz.open(pdf)[9]
assert 'The nine non-traceable 3-connected cubic graphs on 30' in p.get_text()
draw=p.get_drawings()
v=[tuple((d['rect'].tl+d['rect'].br)/2) for d in draw if d['type']=='f' and d['rect'].y1<600 and 1<d['rect'].width<4 and 1<d['rect'].height<4]
assert len(v)==270 and min(math.dist(a,b) for a,b in itertools.combinations(v,2))>2
adj=[set() for _ in v];dist=[];gap=[];edges=0
for d in draw:
 if d['type']!='s' or d['rect'].y1>=600:continue
 for item in d['items']:
  assert item[0]=='l'
  ints=[]
  for pt in (item[1],item[-1]):
   ds=sorted((math.dist(tuple(pt),z),j) for j,z in enumerate(v))
   dist.append(ds[0][0]);gap.append(ds[1][0]-ds[0][0]);ints.append(ds[0][1])
  i,j=ints
  assert i!=j and j not in adj[i]
  adj[i].add(j);adj[j].add(i);edges+=1
assert edges==405 and all(len(a)==3 for a in adj) and max(dist)<1.5 and min(gap)>1
left=set(range(len(v)));components=[]
while left:
 a=min(left);left.remove(a);c={a};stack=[a]
 while stack:
  z=stack.pop()
  for j in adj[z]:
   if j in left:left.remove(j);stack.append(j);c.add(j)
 assert len(c)==30
 components.append(sorted(c))
assert len(components)==9
def graph6(a):
 n=len(a);bits=[int(i in a[j]) for i in range(n) for j in range(i)];bits+=([0]*((-len(bits))%6))
 return chr(n+63)+''.join(chr(63+sum(x<<(5-k) for k,x in enumerate(bits[i:i+6]))) for i in range(0,len(bits),6))
out=[]
for comp in components:
 ren={x:i for i,x in enumerate(comp)}
 a=[sorted(ren[y] for y in adj[x]) for x in comp]
 out.append({'g6':graph6(a),'edges':[[i,j] for i in range(30) for j in a[i] if i<j]})
pathlib.Path('p3/results/nontraceable30.json').write_text(json.dumps(out,indent=2))
pathlib.Path('p3/results/nontraceable30.g6').write_text('\n'.join(x['g6'] for x in out)+'\n')
print('Figure 7: vertices',len(v),'edges',edges,'components',len(components),'endpoint max distance',max(dist),'min nearest-vs-next gap',min(gap))
