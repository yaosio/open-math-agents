import json,random,re
from projection_bound import below,bits,static
s=open('emit_general_local.py').read()
exec(s[s.index('def arr('):s.index('def incl(')])
exec(s[s.index('def staticrule('):s.index('def rule(')])
rows=[r for r in json.load(open('no14-root-proof.json'))['nodes'] if not r.get('terminal')]
random.Random(42).shuffle(rows)
rows=rows[:40]
for r in rows:r["b"]=static(tuple(r["P"]),r["k"])-1
print('rows',len(rows))
for fast in (False,True):
 out=['import WordKey','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
 for i,r in enumerate(rows):
  P=tuple(r['P']);n=len(P);k=r['k'];v=r['b']+1;rr=staticrule(P,k,v)
  out.append(f'def P{i} : Matrix {n} := decode {n} {arr(P)}')
  out.append(f'theorem h{i} : Hard P{i} {k-1} {v-1} := by')
  pre=f'(pred:=fun i=>({arr(below(P))} : Array ℕ)[i.val]!) (succ:=fun i=>({arr(P)} : Array ℕ)[i.val]!)'
  if rr.startswith('.key'):
   _,mask,e=rr.split()
   th='wordKeyCheck_sound '+pre if fast else 'fastKeyCheck_sound'
   out.append(f'  apply {th} (mask:={mask}) (e:=(⟨{e},by decide⟩ : Fin {n}))\n  decide +kernel')
  else:
   _,rem=rr.split(' ',1);_,lst=rem.split('] ',1);lo,hi=lst.split('] ',1);lo+=']'
   th='fastWordPhiCheck_sound' if fast else 'wordPhiCheck_sound'
   out.append(f'  apply {th} {pre} (lower:={lo}) (upper:={hi})\n  decide +kernel')
 out.append(f'#print axioms h{len(rows)-1}\nend SelectionProjection.Certificate')
 open(f'WordStaticBench{int(fast)}.lean','w').write('\n'.join(out))
