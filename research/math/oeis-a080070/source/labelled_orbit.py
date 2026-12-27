"""Exact labelled plane-forest growth M(A+[B])=[M(A)]+M(B)."""
import sys, collections, time
sys.setrecursionlimit(1000000)
def M(f):
    if not f:return ()
    a,b=f[-1]
    return ((a,M(f[:-1])),)+M(b)
def walk(f,depth=0):
    for i,(a,b) in enumerate(f):
        yield a,depth,i==0,i==len(f)-1,not b
        yield from walk(b,depth+1)
def run(N):
    f=();marks=[];lasts=collections.Counter();gaps=collections.Counter();prev=0; worst=1000
    for n in range(1,N+1):
        f=((n,()),)+M(f)
        if f[-1][1]==():
            a=f[-1][0];marks.append((n,a));lasts[a]+=1
            gaps[n-prev]+=1;prev=n
            if n<150:print('mark',n,'birth',a,'age',n-a,'roots',len(f),'count',len(marks),'slack',n-3*len(marks))
        if n>=18:worst=min(worst,n-3*len(marks))
        if n%100==0:
            print('CHECKPOINT',n,'marks',len(marks),'slack',n-3*len(marks),'worst',worst,'distinct label count',len(lasts),'max visits per label',max(lasts.values()),flush=True)
    print('gaps',gaps,'repeated labels',[(k,v) for k,v in lasts.items() if v>1][:50])
    return marks
if __name__=='__main__':run(int(sys.argv[1]))
