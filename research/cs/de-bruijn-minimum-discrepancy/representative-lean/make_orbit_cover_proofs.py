import sys,math
n=int(sys.argv[1]);L=3**n;base=f'OrbitWitness{n}';blk=1024;per=4
chunks=[];mods=[]
for s in range(0,L,blk):
 l=min(blk,L-s)
 chunks.append((s,l,f'cov_{s}_{l}'))
for ix in range(0,len(chunks),per):
 name=f'OrbitCover{n}Part{ix//per}';mods.append(name)
 with open(name+'.lean','w')as f:
  f.write(f'import {base}\nnamespace {base}\nopen ChunkedRange\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 100000\n')
  for s,l,t in chunks[ix:ix+per]:
   f.write(f'theorem {t}:checkRange cover {s} {l}=true:=by decide\n')
  f.write(f'end {base}\n')
with open(f'OrbitCover{n}Finish.lean','w')as f:
 for name in mods:f.write(f'import {name}\n')
 f.write(f'namespace {base}\nopen ChunkedRange\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
 while len(chunks)>1:
  nxt=[]
  for i in range(0,len(chunks),2):
   if i+1==len(chunks):nxt.append(chunks[i]);continue
   s,l,a=chunks[i];s2,l2,b=chunks[i+1];assert s+l==s2
   c=f'cov_{s}_{l+l2}'
   if a!=c and b!=c:f.write(f'theorem {c}:checkRange cover {s} {l+l2}=true:=checkRange_split cover {s} {l} {l2} {a} {b}\n')
   nxt.append((s,l+l2,c))
  chunks=nxt
 f.write(f'theorem allCoverage:checkRange cover 0 {L}=true:={chunks[0][2]}\n#print axioms allCoverage\nend {base}\n')
print(' '.join(mods))
