"""Generate packed, chunked exact witness certificate for arbitrary k,n."""
import json,sys,math
from make_fast_db import tree
n,k=map(int,sys.argv[1:3]);w=json.load(open(sys.argv[3]));w=w['word']if isinstance(w,dict)else w
N=len(w);assert N==k**n
z=w+w[:n-1];inv=[-1]*N
for i in range(N):
    v=sum(z[i+j]*k**j for j in range(n));assert inv[v]==-1;inv[v]=i
p=[0]*k;pd=[];lo=[0]*(k*k);hi=[0]*(k*k)
for a in w:
    pd.extend(p[b]-p[0]+n for b in range(k))
    for i in range(k):
        for j in range(k):
            z=p[i]-p[j];q=i*k+j;lo[q]=min(lo[q],z);hi[q]=max(hi[q],z)
    p[a]+=1
assert len(set(p))==1 and max(b-a for a,b in zip(lo,hi))<=n
bw=(k-1).bit_length();iw=(N-1).bit_length();pw=(2*n+1).bit_length();bias=1<<(pw-1)
name=f'PackedDB{n}x{k}'
with open(name+'.lean','w')as f:
    f.write(f'import PackedAny\nnamespace {name}\nopen ChunkedFinite PackedAny\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2000\n')
    for key,xs,b in [('w',w,bw),('inv',inv,iw),('pd',pd,pw),('ld',[x+bias for x in lo],pw)]:f.write(f'def {key}:Data:={tree(xs,b)}\n')
    f.write(f'def good (i:Nat):Prop:=PackedAny.ok {k} {n} {N} {bw} {iw} {pw} (by decide) w inv pd ld i\ninstance (i:Nat):Decidable (good i):=by unfold good;infer_instance\n')
    def lem(s,t):
        name=f'block_{s}_{t}'
        if t<=32:f.write(f'theorem {name}:∀ i:Fin {t},good ({s}+i.val):=by decide\n')
        else:
            a=lem(s,t//2);b=lem(s+t//2,t-t//2)
            f.write(f'theorem {name}:∀ i:Fin {t},good ({s}+i.val):=ChunkedFinite.split {s} {t//2} {t-t//2} {a} {b}\n')
        return name
    a=lem(0,N)
    f.write(f'theorem certified : ∃ f:Nat→Fin {k},N2Block.IsDeBruijn {n} {k} f ∧ ∀ s L a b,L ≤ {k}^{n} → N2Block.occ f a s L ≤ N2Block.occ f b s L+{n} := PackedAny.result (bw:={bw}) (iw:={iw}) (pw:={pw}) (by decide : 0<{k}) (by simpa only [Nat.zero_add,good] using {a})\n')
    f.write(f'#print axioms {name}.certified\nend {name}\n')
