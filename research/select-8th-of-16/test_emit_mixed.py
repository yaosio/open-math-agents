import json,gzip
from projection_bound import below,add,bits
from disk_oracle import normalize
from static_quick import static
from rank2 import exact_extreme
from symmetric_prefix_certificate import cut_data
D=json.load(open('stratified-median/n12-10.json'));A=D['nodes'];base={};nodes=[];mapid={}
def ext(P,k,v):
 P,k=normalize(tuple(P),k);tag='static' if static(P,k)>=v else 'extreme' if exact_extreme(P,k) is not None and exact_extreme(P,k)>=v else 'unproved';base[tag,P,k]=max(v,base.get((tag,P,k),0));return ['base',tag,P,k,v]
def make(i):
 if i in mapid:return mapid[i]
 r=A[i];P=tuple(r['P']);k=r['k'];b=r['b']
 if r.get('terminal'):
  ans=ext(P,k,b+1);mapid[i]=ans;return ans
 B=below(P);classes=[(P[x],B[x])for x in range(len(P))];seen=set();moves=[]
 for x,y,dr,j,*w in r['rejects']:
  typ=tuple(sorted((classes[x],classes[y])))
  if typ in seen:continue
  seen.add(typ)
  if dr>=0:moves.append(['direct',x,y,dr,make(j)])
  else:
   D,U,c,v,kind,side,h=w;S,j2,X,Y,cc,Q=cut_data(P,D,U,k);assert cc==c and c+v==b
   if kind==1:moves.append(['extra',x,y,D,U,c,side,ext(Q,j2,v)])
   else:
    em=list(bits(S));u,t=em.index(x),em.index(y);Q=add(Q,u,t)if side==0 else add(Q,t,u)
    moves.append(['retained',x,y,D,U,c,side,ext(Q,j2,v)])
 nodes.append([0,i,dict(P=P,k=k,b=b,rule=['branch',moves])])
 ans=['node',0,i];mapid[i]=ans;return ans
root=None
for i in D['roots']:root=make(i)
with gzip.open('minimal-mixed-test.json.gz','wt')as f:json.dump(dict(root=root[1:],nodes=nodes,base=[[tag,P,k,v]for (tag,P,k),v in base.items()]),f)
print('test graph',len(nodes),len(base))
