from pathlib import Path
N=65536;B=1024;n=8
head='''import FastDB8Data
import FastBalance
namespace FastDB8
open ChunkedRange FastBalance FastWindowCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
'''
Path('FastDB8Checks.lean').write_text(head+f'def inverse (i:Nat):Bool:=invCheck {n} {B} w inv i\ndef balance (i:Nat):Bool:=checkBlock {B} {n} 5 w pd ld i\nend FastDB8\n')
mods=[];roots={}
for fun,total,gran in [('inverse',N,1024),('balance',B,16)]:
    step=total//8
    for i in range(8):
        file=f'FastDB8{fun.capitalize()}{i}';mods.append(file)
        with open(file+'.lean','w') as f:
            f.write('import FastDB8Checks\nnamespace FastDB8\nopen ChunkedRange\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2000\n')
            def lem(s,k):
                name=f'{fun}_{s}_{k}'
                if k<=gran:f.write(f'theorem {name} : checkRange {fun} {s} {k}=true := by decide\n')
                else:
                    a=lem(s,k//2);b=lem(s+k//2,k//2)
                    f.write(f'theorem {name} : checkRange {fun} {s} {k}=true := checkRange_split {fun} {s} {k//2} {k//2} {a} {b}\n')
                return name
            root=lem(i*step,step);roots[(fun,i)]=root
            f.write(f'#print axioms {root}\nend FastDB8\n')
with open('FastDB8Finish.lean','w')as f:
    for file in mods:f.write(f'import {file}\n')
    f.write('namespace FastDB8\nopen ChunkedRange FastBalance FastWindowCheck\nset_option maxHeartbeats 0\n')
    def merge(fun,s,n,total):
        if n==1:return roots[(fun,s)]
        step=total//8;k=n*step
        a=merge(fun,s,n//2,total);b=merge(fun,s+n//2,n//2,total)
        name=f'{fun}_{s*step}_{k}'
        f.write(f'theorem {name} : checkRange {fun} {s*step} {k}=true := checkRange_split {fun} {s*step} {k//2} {k//2} {a} {b}\n')
        return name
    a=merge('inverse',0,8,N);b=merge('balance',0,8,B)
    orig=Path('FastDB8Proof.lean').read_text()
    f.write(orig[orig.index('theorem db :'):])
Path('FastDB8Modules.txt').write_text('\n'.join(mods)+'\n')
