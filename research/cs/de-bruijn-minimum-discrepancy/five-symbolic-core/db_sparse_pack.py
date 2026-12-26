"""Compact sparse certificate: delta-coded sorted ordinary orbit reps,
one byte per reservoir ID, one 32-bit word per equal-tail swap.
The exceptional core is regenerated from the three fixed seed files.
Gzip the resulting bytes; no full word needed for exact replay."""
import sys,json,gzip,struct
from db_reservoir_domains_fast import comps
from db_symbolic_five_core import build
B=list(comps(5,5));ix={z:i for i,z in enumerate(B)}
def putvar(buf,v):
 assert v>=0
 while v>=128:buf.append((v&127)|128);v>>=7
 buf.append(v)
def pack(path,out):
 d=json.load(open(path));n=d['n'];m=5**(n-1);o=sorted(d['ordinary']);s=d['swaps']
 buf=bytearray(b'DBT1'+struct.pack('<III',n,len(o),len(s)));prev=0
 for w,z in o:
  putvar(buf,w-prev);buf.append(ix[tuple(z)]);prev=w
 for a,b in s:
  assert a%m==b%m;buf+=struct.pack('<I',a*5+b//m)
 gzip.open(out,'wb',compresslevel=9).write(buf)
def unpack(path,out):
 buf=gzip.open(path,'rb').read();assert buf[:4]==b'DBT1';n,O,S=struct.unpack('<III',buf[4:16]);m=5**(n-1);off=16
 def getvar():
  nonlocal off
  v=0;k=0
  while True:
   b=buf[off];off+=1;v|=(b&127)<<k
   if b<128:return v
   k+=7
 ordinary=[];prev=0
 for _ in range(O):
  prev+=getvar();z=B[buf[off]];off+=1;ordinary.append([prev,z])
 swaps=[]
 for _ in range(S):
  v,=struct.unpack('<I',buf[off:off+4]);off+=4;a,b=divmod(v,5);swaps.append([a,b*m+a%m])
 assert off==len(buf)
 json.dump({'n':n,'core':build(n),'ordinary':ordinary,'swaps':swaps},open(out,'w'))
if __name__=='__main__':(pack if sys.argv[1]=='pack' else unpack)(*sys.argv[2:])
