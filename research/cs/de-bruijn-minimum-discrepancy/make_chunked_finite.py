import gzip,json,sys
def packed(xs,b):
    return '0x'+format(sum(x<<(b*i) for i,x in enumerate(xs)), 'x')
def data(n):
    if n==3: w=json.load(open('dblane-3-4-mixed.json'))
    else: w=[(x>>i)&3 for x in gzip.open(f'quaternary-word-{n}.2bit.gz','rb').read() for i in (6,4,2,0)]
    N=len(w);assert N==4**n
    inv=[-1]*N
    for i in range(N):
        v=sum(w[(i+j)%N]*4**j for j in range(n))
        assert inv[v]==-1
        inv[v]=i
    c=[0]*4; ps=[]; low=[0]*16; high=[0]*16
    for x in w:
        ps.extend([c[a]-c[0]+n for a in range(4)])
        for a in range(4):
            for b in range(4):
                v=c[a]-c[b];j=a*4+b
                low[j]=min(low[j],v);high[j]=max(high[j],v)
        c[x]+=1
    assert len(set(c))==1
    assert max(b-a for a,b in zip(low,high))<=n
    width=5;assert max(ps)<2**width and min(ps)>=0
    return N,packed(w,2),packed(inv,2*n),packed(ps,width),packed([x+16 for x in low],width),width

def write(n,benchmark=False):
    N,w,inv,pd,ld,width=data(n)
    with open(f'ChunkedDB{n}{"Bench" if benchmark else ""}.lean','w') as f:
        f.write(f'import ChunkedFinite\nnamespace ChunkedDB{n}'+('Bench' if benchmark else '')+'\nopen ChunkedFinite\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
        for k,v,b,count in [('w',w,2,N),('inv',inv,2*n,N),('pd',pd,width,4*N),('ld',ld,width,16)]:
            z=int(v,16);mask=(1<<(64*b))-1
            xs=[hex((z>>(64*b*i))&mask) for i in range((count+63)//64)]
            def tree(xs):
                if len(xs)==1:return f'.leaf {xs[0]}'
                c=len(xs)//2
                return f'.node {c} ({tree(xs[:c])}) ({tree(xs[c:])})'
            f.write(f'def {k} : Data := {tree(xs)}\n')
        f.write(f'def good (i:Nat):Prop:=ok {n} {N} w inv pd ld {width} i\ninstance (i:Nat):Decidable (good i):=by unfold good;infer_instance\n')
        if benchmark:
            f.write('theorem block0 : ∀ i:Fin 64,good (32768+i.val) := by decide\n')
        else:
            count=64
            def lem(s,k):
                name=f'block_{s}_{k}'
                if k<=count:f.write(f'theorem {name} : ∀ i:Fin {k},good ({s}+i.val) := by decide\n')
                else:
                    a=lem(s,k//2);b=lem(s+k//2,k//2)
                    f.write(f'theorem {name} : ∀ i:Fin {k},good ({s}+i.val) := split {s} {k//2} {k//2} {a} {b}\n')
                return name
            full=lem(0,N)
            f.write(f'theorem certified : ∃ f:Nat→Fin 4,N2Block.IsDeBruijn {n} 4 f ∧ ∀ s L a b,L≤4^{n} → N2Block.occ f a s L≤N2Block.occ f b s L+{n} := result (by simpa only [Nat.zero_add, good] using {full})\n')
            f.write(f'#print axioms ChunkedDB{n}.certified\n')
        f.write(f'end ChunkedDB{n}'+('Bench' if benchmark else '')+'\n')
if __name__=='__main__':
    for n in map(int,sys.argv[1:]): write(n,n==8)
