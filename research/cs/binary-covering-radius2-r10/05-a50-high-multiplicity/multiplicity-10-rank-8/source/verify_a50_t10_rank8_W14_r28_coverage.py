import glob
src={}
for p in glob.glob('a50-t10-rank8-W14-r28-w*-a*-b*.out'):
    w,a,b=map(lambda s:int(s[1:]),p.split('-')[-3:][0:2]+[p.split('-')[-1].split('.')[0]])
    src[w,a,b]=sum(1 for l in open(p) if l.strip())
assert len(src)==32 and sum(src.values())==356054
def parse(p, tag):
    d={}
    for l in open(p):
        s=l.split()
        if len(s)>=6 and s[0]==tag:
            k=tuple(map(int,s[1:6]))
            assert k not in d,(p,k)
            d[k]=s[6:]
    return d
b3=parse('a50-t10-rank8-W14-r28-screen3-full.out','BAD')
live=parse('a50-t10-rank8-W14-r28-screen3-full.out','LIVE')
b4=parse('a50-t10-rank8-W14-r28-screen4.out','BAD')
w10=parse('a50-t10-rank8-W14-r28-w10-screen4.out','BAD')
assert set(live)==set(b4)
allkeys=set(b3)|set(b4)|set(w10)
assert len(allkeys)==sum(src.values())==len(b3)+len(b4)+len(w10)
assert allkeys=={(28,w,a,b,i) for (w,a,b),n in src.items() for i in range(n)}
for name,d in [('screen3',b3),('screen4',b4),('w10',w10)]:
    a=parse('a50-t10-rank8-W14-r28-'+name+'-audit.log','PASS')
    assert set(a)==set(d),(name,len(a),len(d))
print('PASS: all 356054 orbits covered exactly once and independently refuted')
