import json,sys,itertools,numpy as np
D=json.load(open(sys.argv[1]));F=np.array(list(itertools.product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64)
phases=[]
for line in open(sys.argv[2]):
 q=list(map(int,line.split()));assert len(q)==q[0]+1;phases.append({v for v in q[1:] if 0<v<=2187})
base=D['nv']-len(D['reps'])-1
records=[]
for i,(T,anchor,words) in enumerate(D['reps']):
 A=np.array(words);X=set((A@pw+1).tolist());hits=[len(X&P) for P in phases];p=int(np.argmax(hits));allowed=int(np.all(np.count_nonzero(F[:,None,:]!=A[None,:,:],axis=2)>=3,axis=1).sum())
 records.append((base+2+i,p,hits[p],allowed,i))
records.sort(key=lambda z:(-z[2],z[3],z[4]))
for z in records:print(*z)
