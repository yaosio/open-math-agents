"""Convert an already generated exact batch file to the verified
block-local gather checker at its lane width."""
import re,sys
w=int(sys.argv[1])
if w<1 or w&(w-1):raise ValueError(w)
s=open('emit_block_gather_pilot.py').read()
exec(s[s.index('def group'):s.index('for i in (0,1)')].replace('==8192',f'=={w}'))
p=open(sys.argv[2]).read()
ns=re.compile(r'namespace (SelectionProjection\.Certificate\.WideGeneral\.GlobalBatch_\d+)\n(.*?)end \1',re.S)
out=[f'import GlobalExactClaims\nimport CachedMasks{w}\nimport BlockLocalGather\nset_option Elab.async false\n']
for m in ns.finditer(p):
 ss=m[0];a,b=ss.split('def batchData : GlobalAutoBatch :=')
 runs=list(re.finditer(r'deltaRunTree \d+ \[[^]]+\]',b));assert len(runs)==2
 a+='def pGroups : BlockRunTree := '+group(runs[0][0])+'\n'
 a+='def qGroups : BlockRunTree := '+group(runs[1][0])+'\n'
 b=b[:runs[0].start()]+'pGroups.runs'+b[runs[0].end():runs[1].start()]+'qGroups.runs'+b[runs[1].end():]
 ss=a+'def batchData : GlobalAutoBatch :='+b
 ss=re.sub(r'check(?:Direct|Auto|SharedRect)?(?: CachedMasks\d+.masks)? BT T.count=true',f'checkBlock CachedMasks{w}.masks BT T.count pGroups qGroups=true',ss)
 ss=re.sub(r'proof(?:Direct|Auto|SharedRect)?(?: CachedMasks\d+.masks)? BT hCapacity hCount checked',f'proofBlock CachedMasks{w}.masks BT hCapacity hCount pGroups qGroups rfl rfl checked',ss)
 assert 'checkBlock' in ss and 'proofBlock' in ss
 ss=re.sub(r'^#print axioms .*\n','',ss,flags=re.M)
 out.append(ss+'\n')
open(sys.argv[3],'w').write(''.join(out))
print(len(out)-1,'batches',sum(map(len,out)),'bytes')
