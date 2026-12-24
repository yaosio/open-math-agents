"""Construct the actual Lean proof DAG of chunk inputs, with no
assumed claims. Refuse missing, overlapping or out-of-order sources."""
import sys,json,pathlib
files=[pathlib.Path(p)for p in sys.argv[2:]]
chunks=sorted([(json.load(open(str(p)+'.index.json')),p)for p in files],key=lambda z:z[0]['start'])
out=['import '+p.stem for _,p in chunks]+['namespace SelectionProjection.Certificate.WideGeneral.Assembly','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
proved={};nextid=0
for d,p in chunks:
 st=d['start'];assert st==nextid;nextid+=d['count']
 ns='Chunk'+str(st)
 inputs=[]
 for key,i in d['external']:
  key=tuple(key);assert i==len(inputs);ps,j=proved[key];assert ps<st
  inputs.append(f'Chunk{ps}.c{j} H{ps}')
 if d.get('input_tree'):
  def tree(a,b):
   if a==b:return 'True.intro'
   if a+1==b:return '('+inputs[a]+').sound'
   m=(a+b)//2
   return '⟨'+tree(a,m)+','+tree(m,b)+'⟩'
  out.append(f'theorem H{st} : {ns}.InputSound := '+tree(0,len(inputs)))
 else:
  out.append(f'theorem H{st} : {ns}.InputSound := inputListSound ['+', '.join(inputs)+f'] {ns}.externalData rfl')

 for key,i in d['nodes']:
  key=tuple(key);assert key not in proved;proved[key]=(st,i)
last,p=chunks[-1];st=last['start'];ns='Chunk'+str(st)
if 'theorem finalNo28 ' in p.read_text():
 out.append(f'theorem finalNo28 : ¬ ∃ t : LTSSelect16Statement.Tree,t.Selects8 ∧ t.depth≤28 := {ns}.finalNo28 H{st}')
 out.append('#print axioms finalNo28')
else:
 lastidx=last['nodes'][-1][1]
 out.append(f'theorem finalClaim : ({ns}.c{lastidx} H{st}).data.Sound := {ns}.finalClaim H{st}')
 out.append('#print axioms finalClaim')
out.append('end SelectionProjection.Certificate.WideGeneral.Assembly')
open(sys.argv[1],'w').write('\n'.join(out)+'\n')
print('assembled',len(chunks),'chunks',nextid,'nodes')
