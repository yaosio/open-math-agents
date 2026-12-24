import re
from pathlib import Path
s=Path('Transpose16.lean').read_text();rs=[(int(d),int(m,16))for d,m in re.findall(r'\((\d+),0x([0-9a-f]+)\)',s)[:4]];assert len(rs)==4
w=8192;f=(1<<w)-1
def lit(v,bits):
 if bits<=32768:return hex(v)
 h=bits//2
 return f'(Masks8192.join {lit(v&((1<<h)-1),h)} {lit(v>>h,bits-h)} {h})'
r=[(d*w,sum(f<<(w*i)for i in range(256)if M>>i&1))for d,M in rs]
t='['+', '.join(f'({d},{lit(M,w*256)})'for d,M in r)+']'
Path('CachedMasks8192.lean').write_text(f'''import Masks8192
import CachedTransposeMasks
namespace SelectionProjection.Certificate.WideGeneral
namespace CachedMasks8192
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
def tr : BitRoute := {t}
theorem htr:tr=transposeRoute.map (fun p=>(p.1*8192,planeConst 8192 256 p.2)) := by decide +kernel
def masks:CachedBatchMasks 8192:=⟨Masks8192.masks,tr,htr⟩
#print axioms masks
end CachedMasks8192
end SelectionProjection.Certificate.WideGeneral
''')
