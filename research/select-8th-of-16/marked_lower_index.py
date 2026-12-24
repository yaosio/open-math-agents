"""Import ordinary lower facts from independently replayed full exact graph.
Exploratory index only; final marked proof must expand/check its dependencies."""
import gzip,json,struct
from disk_oracle import normalize
d=json.load(gzip.open('root-topological-exact-cover.json.gz','rt'))
out={}
for _,__,a in d['nodes']:
    P,k=normalize(tuple(a['P']),a['k']);v=a['b']+1
    if len(P)>=13:out[P,k]=max(v,out.get((P,k),0))
for _,a,k,b in d['base']:
    P,k=normalize(tuple(a),k)
    if len(P)>=13:out[P,k]=max(b+1,out.get((P,k),0))
with open('marked-lower-index.bin','wb') as f:
    for (P,k),v in out.items():f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
print('ordinary exact lower facts projected to n>=13:',len(out))
