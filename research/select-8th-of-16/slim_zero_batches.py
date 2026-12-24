"""Factor repeated per-batch theorem wrappers into GlobalAutoBatch.
Only independent certificate data and one closed check remain."""
import re,sys,pathlib
src=pathlib.Path(sys.argv[1]);dst=pathlib.Path(sys.argv[2])
s=src.read_text();names=0;out=['import GlobalExactClaims','import GlobalAutoBatch']
blocks=re.split(r'(?=^namespace SelectionProjection\.Certificate\.WideGeneral\.GlobalBatch_)',s,flags=re.M)[1:]
for b in blocks:
    name=b.splitlines()[0].split()[-1].split('.')[-1]
    def val(n):
        line=next(x for x in b.splitlines()if x.startswith('def '+n+' ')or x.startswith('def '+n+':'))
        return line.split(':=',1)[1].strip()
    width=int(val('width'));k=(width-1).bit_length();assert 2**k==width
    pr,qr,qroute,coords,d,u,r,rs=(val(n)for n in ['PR','QR','Qroute','coords','D','U','R','rs'])
    out.extend([f'namespace SelectionProjection.Certificate.WideGeneral.{name}','open GlobalExactClaims',
        'set_option maxRecDepth 1000000','set_option maxHeartbeats 200000000','def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)',
        f'def batchData : GlobalAutoBatch := ⟨{k},{pr},{qr},{qroute},{coords},{d},{u},{r},{rs}⟩',
        'theorem checked : batchData.check BT T.count=true := by decide +kernel',
        'def batchProof : GlobalBatchProof T := batchData.proof BT hCapacity hCount checked',
        '#print axioms checked','#print axioms batchProof',
        f'end SelectionProjection.Certificate.WideGeneral.{name}'])
    names+=1
dst.write_text('\n'.join(out)+'\n')
print('batches',names,'before',src.stat().st_size,'after',dst.stat().st_size)
