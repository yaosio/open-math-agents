"""Extract min-distance>=3 binary [12,6] representatives from Tsonka's published classification.
Source https://www.moi.math.bas.bg/~tsonka/TNK.htm ; data TNK_dim6.txt.
"""
import json,collections,sys,hashlib
path=sys.argv[1];raw=open(path,'rb').read();print('sha256',hashlib.sha256(raw).hexdigest(),'bytes',len(raw))
lines=raw.decode('ascii').split();assert len(lines)%9==0
D=[];alln=0
for i in range(0,len(lines),9):
 k,n,q=map(int,lines[i:i+3]);rows=lines[i+3:i+9]
 assert k==6 and q==2 and all(len(r)==n and set(r)<={'0','1'}for r in rows)
 if n!=12:continue
 alln+=1
 a=[sum((int(row[j])<<u)for u,row in enumerate(rows))for j in range(n)]
 w=[sum((x&u).bit_count()%2 for x in a)for u in range(1,64)]
 if min(w)>=3:D.append(a)
print('all length12',alln,'min>=3',len(D),'distribution',collections.Counter(min(sum((x&u).bit_count()%2 for x in a)for u in range(1,64))for a in D))
json.dump(D,open('a49-B18-m3-tsonka-orbits.json','w'))
