"""Stratified real-batch pilot across the whole chronological certificate.
No full kernel check is attempted. Preserve exactly the run sequences."""
import re,sys
p=open('emit_block_gather_pilot.py').read()
exec(p[p.index('def group'):p.index('for i in (0,1)')])
s=open('ClusterWideSlimBatches.lean').read()
ns=re.compile(r'namespace (SelectionProjection\.Certificate\.WideGeneral\.GlobalBatch_\d+)\n(.*?)end \1',re.S)
parts=list(ns.finditer(s));assert len(parts)==220
for name,lo,hi,k in [('Direct',0,137,12),('Twin',137,220,8)]:
    # evenly spaced centers; never change the selected batches
    indices=[lo+((2*i+1)*(hi-lo))//(2*k)for i in range(k)]
    out=['import GlobalExactClaims\nimport CachedMasks8192\nimport BlockLocalGather\n']
    for i in indices:
        m=parts[i];ss=m[0];assert int(m[1][-5:])==i
        a,b=ss.split('def batchData : GlobalAutoBatch :=')
        runs=list(re.finditer(r'deltaRunTree \d+ \[[^]]+\]',b));assert len(runs)==2
        a+='def pGroups : BlockRunTree := '+group(runs[0][0])+'\n'
        a+='def qGroups : BlockRunTree := '+group(runs[1][0])+'\n'
        b=b[:runs[0].start()]+'pGroups.runs'+b[runs[0].end():runs[1].start()]+'qGroups.runs'+b[runs[1].end():]
        ss=a+'def batchData : GlobalAutoBatch :='+b
        ss=ss.replace('checkDirect BT T.count=true','checkBlock CachedMasks8192.masks BT T.count pGroups qGroups=true')
        ss=ss.replace('proofDirect BT hCapacity hCount checked','proofBlock CachedMasks8192.masks BT hCapacity hCount pGroups qGroups rfl rfl checked')
        assert 'checkBlock' in ss and 'proofBlock' in ss
        # Actual complete local inference proof remains. Do not print each
        # axiom set; it is already proven by the generic theorem.
        ss=re.sub(r'^#print axioms .*\n','',ss,flags=re.M)
        out.append(ss+'\n')
    open(f'StratifiedBlock{name}.lean','w').write(''.join(out))
    print(name,indices,'source bytes',sum(map(len,out)))
