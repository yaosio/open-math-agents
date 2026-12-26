import sys,json
n=int(sys.argv[1]);data=json.load(open(f'db-orbit-witness-{n}.json'));L=len(data['ordinary']);# ordinary sorted
original=json.load(open(f'dbterminal-pruned-{n}-5.json'));T=L+len(original['core']['cycles'])
B=f'OrbitRows{n}';blk=512;per=4
chunks=[];mods=[]
for prefix,funct,total in [('row','check',L),('rank','rankCheck',T)]:
 C=[(s,min(blk,total-s),f'{prefix}_{s}_{min(blk,total-s)}')for s in range(0,total,blk)]
 # rank checks are much cheaper than raw key; use 2048 lengths
 if prefix=='rank':C=[(s,min(2048,total-s),f'{prefix}_{s}_{min(2048,total-s)}')for s in range(0,total,2048)]
 chunks.append((prefix,funct,C))
 for ix in range(0,len(C),per):
  name=B+prefix.capitalize()+'Part'+str(ix//per);mods.append(name)
  with open(name+'.lean','w')as f:
   f.write(f'import {B}Data\nnamespace {B}\nopen ChunkedRange\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 100000\n')
   for s,l,t in C[ix:ix+per]:f.write(f'theorem {t}:checkRange {funct} {s} {l}=true:=by decide\n')
   f.write(f'end {B}\n')
with open(B+'Finish.lean','w')as f:
 for m in mods:f.write(f'import {m}\n')
 f.write(f'namespace {B}\nopen ChunkedRange\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
 for prefix,funct,C in chunks:
  while len(C)>1:
   nxt=[]
   for i in range(0,len(C),2):
    if i+1==len(C):nxt.append(C[i]);continue
    s,l,a=C[i];s2,l2,b=C[i+1];c=f'{prefix}_{s}_{l+l2}';assert s+l==s2
    f.write(f'theorem {c}:checkRange {funct} {s} {l+l2}=true:=checkRange_split {funct} {s} {l} {l2} {a} {b}\n')
    nxt.append((s,l+l2,c))
   C=nxt
  f.write(f'theorem all{prefix.capitalize()}:checkRange {funct} 0 {C[0][1]}=true:={C[0][2]}\n#print axioms all{prefix.capitalize()}\n')
 f.write(f'end {B}\n')
print(' '.join(mods))
