"""Generate compact, kernel-only reflection certificate: window inverse,
64-letter local blocks and three prefix differences per block."""
import gzip,json,sys
def bits(xs,b):
    out=bytearray((len(xs)*b+7)//8)
    for i,x in enumerate(xs):
        assert 0<=x<1<<b
        j,k=divmod(i*b,8);v=x<<k
        while v:
            out[j]|=v&255;v>>=8;j+=1
    return int.from_bytes(out,'little')
def tree(xs,b):
    a=[hex(bits(xs[i:i+64],b))for i in range(0,len(xs),64)]
    def make(a):
        if len(a)==1:return f'.leaf {a[0]}'
        c=len(a)//2;return f'.node {c} ({make(a[:c])}) ({make(a[c:])})'
    return make(a)
def generate(n):
    if n==3:w=json.load(open('dblane-3-4-mixed.json'))
    else:w=[(x>>i)&3 for x in gzip.open(f'quaternary-word-{n}.2bit.gz','rb').read()for i in (6,4,2,0)]
    N=len(w);assert N==4**n;B=N//64;assert B*64==N
    inv=[-1]*N;z=w+w[:n-1]
    for i in range(N):
        v=sum(z[i+j]*4**j for j in range(n));assert inv[v]==-1;inv[v]=i
    p=[0]*4;seeds=[];lo=[0]*16;hi=[0]*16
    for i,x in enumerate(w):
        if i%64==0:seeds.extend([p[a]-p[0]+16 for a in range(1,4)])
        for a in range(4):
            for b in range(4):
                j=4*a+b;v=p[a]-p[b];lo[j]=min(lo[j],v);hi[j]=max(hi[j],v)
        p[x]+=1
    assert len(set(p))==1 and max(b-a for a,b in zip(lo,hi))<=n
    with open(f'FastDB{n}Data.lean','w')as f:
        f.write(f'import FastWindowCheck\nnamespace FastDB{n}\nopen ChunkedFinite\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
        for key,xs,b in [('w',w,2),('inv',inv,2*n),('pd',seeds,5),('ld',[x+16 for x in lo],5)]:f.write(f'def {key} : Data := {tree(xs,b)}\n')
        f.write(f'end FastDB{n}\n')
    with open(f'FastDB{n}Proof.lean','w')as f:
        f.write(f'import FastDB{n}Data\nimport FastBalance\nnamespace FastDB{n}\nopen ChunkedRange FastBalance FastWindowCheck\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2000\n')
        f.write(f'def inverse (i:Nat):Bool:=invCheck {n} {B} w inv i\ndef balance (i:Nat):Bool:=checkBlock {B} {n} 5 w pd ld i\n')
        def lem(s,k,maxk,fun):
            name=f'{fun}_{s}_{k}'
            if k<=maxk:f.write(f'theorem {name} : checkRange {fun} {s} {k}=true := by decide\n')
            else:
                a=lem(s,k//2,maxk,fun);b=lem(s+k//2,k//2,maxk,fun)
                f.write(f'theorem {name} : checkRange {fun} {s} {k}=true := checkRange_split {fun} {s} {k//2} {k//2} {a} {b}\n')
            return name
        a=lem(0,N,1024,'inverse');b=lem(0,B,16,'balance')
        f.write(f'theorem db : N2Block.IsDeBruijn {n} 4 (ChunkedFinite.letter w {N}) := db_of_inverse (by decide : {n}≤64) (by decide : 64*{B}=4^{n}) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 {N} {a} i)\n')
        f.write(f'theorem bal : ∀ s L (a b:Fin 4), N2Block.occ (ChunkedFinite.letter w {N}) a s L≤N2Block.occ (ChunkedFinite.letter w {N}) b s L+{n} := balance_of_blocks (by decide : 0<{B}) (fun i=>by simpa [balance] using checkRange_sound balance 0 {B} {b} i)\n')
        f.write(f'theorem certified : ∃ w:Nat→Fin 4,N2Block.IsDeBruijn {n} 4 w ∧ ∀ s L (a b:Fin 4),L≤4^{n} → N2Block.occ w a s L≤N2Block.occ w b s L+{n} := ⟨ChunkedFinite.letter w {N},db,fun s L a b _=>bal s L a b⟩\n#print axioms FastDB{n}.certified\nend FastDB{n}\n')
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):generate(n)
