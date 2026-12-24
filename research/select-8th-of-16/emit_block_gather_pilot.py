"""Rebracket sorted run trees by global claim block, without changing
the sequence of (claim ID, run length) or any comparison data."""
import re,sys
def group(s):
    m=re.fullmatch(r'deltaRunTree \d+ \[([^]]+)\]',s)
    prev=0; blocks=[]
    for code in map(int,m[1].split(',')):
        prev+=code//32; log=code%32;b=prev//256
        if not blocks or blocks[-1][0]!=b:blocks.append((b,[]))
        row=blocks[-1][1]
        row.append((prev,log))
    assert sum(1<<l for _,rs in blocks for _,l in rs)==8192
    def renderBlock(b,rs):
        prev=0;cs=[]
        for i,l in rs:cs.append((i-prev)*32+l);prev=i
        return '(.block '+str(b)+' (deltaRunTree '+str((len(cs)-1).bit_length())+' '+str(cs)+'))'
    def tree(rs):
        if len(rs)==1:return renderBlock(*rs[0])
        h=len(rs)//2
        return '(.join '+tree(rs[:h])+' '+tree(rs[h:])+')'
    print('blocks',len(blocks),'runs',sum(len(rs)for b,rs in blocks), file=sys.stderr)
    return tree(blocks)

for i in (0,1):
    f=f'ClusterSharedRectPilot{i}'
    s=open(f+'.lean').read().replace('import GlobalSharedRectBatch','import BlockLocalGather')
    parts=s.split('def batchData : GlobalAutoBatch :=')
    new=parts[0]
    for part in parts[1:]:
        runs=list(re.finditer(r'deltaRunTree \d+ \[[^]]+\]',part))
        assert len(runs)==2, len(runs)
        new+='def pGroups : BlockRunTree := '+group(runs[0][0])+'\n'
        new+='def qGroups : BlockRunTree := '+group(runs[1][0])+'\n'
        part=part[:runs[0].start()]+'pGroups.runs'+part[runs[0].end():runs[1].start()]+'qGroups.runs'+part[runs[1].end():]
        new+='def batchData : GlobalAutoBatch :='+part
    new=new.replace('checkSharedRect CachedMasks8192.masks BT T.count=true','checkBlock CachedMasks8192.masks BT T.count pGroups qGroups=true')
    new=new.replace('proofSharedRect CachedMasks8192.masks BT hCapacity hCount checked','proofBlock CachedMasks8192.masks BT hCapacity hCount pGroups qGroups rfl rfl checked')
    open(f'BlockGatherPilot{i}.lean','w').write(new)
