import sys,pathlib,json,hashlib
M=json.load(open(sys.argv[1]));name=sys.argv[2];a=next(x for x in M if x['file']==name);p=pathlib.Path(sys.argv[3]);src=p/a['retained'];dst=p/a['file'];assert not dst.exists()
with src.open('rb') as f, dst.open('xb') as g:
 assert f.readline().decode()==a['retained_header'];h=hashlib.sha256();b=a['header'].encode();g.write(b);h.update(b);n=a['body_bytes']
 while n:
  b=f.read(min(n,4*1024**2));assert b;g.write(b);h.update(b);n-=len(b)
 assert h.hexdigest()==a['sha256']
print('restored independently verified SHA256',dst.name)
