import json,gzip
from projection_bound import below,add,bits
from disk_oracle import normalize
from symmetric_prefix_certificate import cut_data
D=json.load(open('prefix-case-1-no.json'));A=D['nodes'];base={};nodes=[];mapid={}
def ext(P,k,v):
 P,k=normalize(tuple(P),k);base[P,k]=max(v,base.get((P,k),0));return ['base','unproved',P,k,v]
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
root=make(D['root'])
with gzip.open('minimal-test.json.gz','wt')as f:json.dump(dict(root=root[1:],nodes=nodes,base=[['unproved',P,k,v]for (P,k),v in base.items()]),f)
print('test graph',len(nodes),len(base))
