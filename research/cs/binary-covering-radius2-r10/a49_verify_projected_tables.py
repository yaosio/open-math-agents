"""Exact compare sorted integral population lists and report work counts."""
def parse(files,marked):
 out={};rows=[];nodes=secs=0
 for f in files:
  for l in open(f):
   if l.startswith('KEEP '):rows.append(l.strip())
   if l.startswith('PROFILE '):
    s=l.split();k=(int(s[1]),int(s[3]))if marked else int(s[1])
    assert k not in out
    out[k]=sorted(rows);assert len(rows)==int(s[10]);rows=[];nodes+=int(s[5]);secs+=float(s[12])
 assert not rows
 return out,nodes,secs
a,n,t=parse(['a49-B18-root8-k4-universal.log','a49-B18-root8-k4-extra.log'],False)
for f in ['a49-B18-root8-k4-independent.log','a49-B18-root8-dual-interval.log']:
 b,m,s=parse([f],False);assert a==b and len(a)==105
 print('PASS',f,len(b),'nodes',n,m,'seconds',t,s)
a,n,t=parse(['a49-19-root8-spectrum.log'],True)
b,m,s=parse(['a49-19-root8-independent.log'],True)
assert a==b and len(a)==689
print('PASS 19/30',len(b),'survivor profiles',sum(bool(v)for v in b.values()),'nodes',n,m,'seconds',t,s)
