"""Convert the public JSON certificate to a lossless compact binary input.
Every integer/type/range and node shape is checked, and C++ checker
verifies all mathematical claims from scratch.
"""
import base64,json,lzma,struct,sys
from pathlib import Path
assert __debug__
def pack(src,dst):
    raw=Path(src).read_bytes()
    if str(src).endswith('.b64'):raw=lzma.decompress(base64.b64decode(raw))
    n,records=json.loads(raw)
    assert type(n)==int and 1<=n<=16
    assert type(records)==list
    out=bytearray(b'SSC1'+bytes([n])+struct.pack('<I',len(records)))
    def emit(t):
        assert type(t)==list
        if len(t)==4:
            c,f,p,m=t
            assert type(c)==int and c in (0,1)
            assert type(f)==list and len(f)==(n+1-c)//2
            assert all(type(i)==int and -1<=i<=1 for i in f)
            out.append(c+1);out.extend(i+1 for i in f)
            emit(p);emit(m)
        else:
            assert len(t)==3+2*n
            assert all(type(i)==int and 0<=i<=n+1 for i in t)
            out.append(0);out.extend(t)
    for rec in records:
        assert type(rec)==list and len(rec)==2
        k,t=rec
        assert type(k)==int and 0<=k<2**32
        out.extend(struct.pack('<I',k));emit(t)
    Path(dst).write_bytes(out)
    print(f'{n} runs; {len(raw):,} JSON bytes -> {len(out):,} packed bytes')
if __name__=='__main__':pack(*sys.argv[1:])
