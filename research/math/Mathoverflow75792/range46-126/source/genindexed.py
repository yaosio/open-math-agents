"""Indexed local dependencies and logarithmic Pratt primality certificates."""
from pathlib import Path
import json,sys,math,re,collections
from sympy import factorint,primitive_root
from range_shared import cheap
from frontier import upper
p=Path('intcomplexity');lo,hi=map(int,sys.argv[1:3]);K=2*hi-1;E=upper(K);ss=(p/f'lean/Range{lo}to{hi}.lean').read_text();rows=json.load(open(p/f'rows-{lo}-{hi}.json'));rows.sort(key=lambda r:r['m']);idx={r['m']:i for i,r in enumerate(rows)}
P={p for row in rows for p,e in row['fs']};cert={};todo=list(P)
while todo:
 q=todo.pop()
 if q==2 or q in cert:continue
 fs={int(p):int(e) for p,e in factorint(q-1).items()};assert math.prod(p**e for p,e in fs.items())==q-1
 a=int(primitive_root(q));assert pow(a,q-1,q)==1 and all(pow(a,(q-1)//p,q)!=1 for p in fs)
 cert[q]=(a,q.bit_length(),[p for p,e in fs.items() for _ in range(e)]);todo.extend(fs)
pratt=(p/'lean/Pratt.lean').read_text();pratt=pratt[pratt.index('namespace FastPrime'):];pratt=re.sub(r'^#print axioms.*\n','',pratt,flags=re.M)
start=ss.index('theorem p2 : Nat.Prime 2');middle=ss.index('/-\nA finite certificate');end=ss.index('def ps : List ℕ');prefix=ss[:start];prefix=prefix[:prefix.index('namespace PowerTwoRange')]+pratt+'\n'+prefix[prefix.index('namespace PowerTwoRange'):]
body=ss[middle:end];body=body.replace('  addCode : ℕ\n  code : ℕ','  addCode : ℕ\n  code : ℕ\n  dep : List ℕ')
insert='''def localRows (L : Array Row) (r : Row) : List Row :=
  r.dep.filterMap (fun i => L[i]?)

lemma localRows_subset {L : Array Row} {r q : Row} (h : q ∈ localRows L r) : q ∈ L.toList := by
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp h
  exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? he)

'''
body=body.replace('def checkRow (primes : List ℕ) (L : List Row)',insert+'def checkRow (primes : List ℕ) (L : Array Row)')
body=body.replace('sumSplits L r.m r.k (List.range','sumSplits (localRows L r) r.m r.k (List.range').replace('splits L r.m r.k (divs r.fs)','splits (localRows L r) r.m r.k (divs r.fs)')
body=body.replace('{L : List Row} (r : Row) (ih : Below L r.m)','{L : Array Row} (r : Row) (ihGlobal : Below L.toList r.m)')
body=body.replace('  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc','  have ih : Below (localRows L r) r.m := fun q hm hlt => ihGlobal q (localRows_subset hm) hlt\n  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc')
body=body.replace('{L : List Row} (hc : L.all (checkRow primes L) = true) (M : ℕ) :\n    Below L M','{L : Array Row} (hc : L.toList.all (checkRow primes L) = true) (M : ℕ) :\n    Below L.toList M')
Pdata='def pData : List FastPrime.PCert := [\n'+',\n'.join(f'  ⟨{q},{a},{f},['+', '.join(map(str,fs))+']⟩' for q,(a,f,fs) in sorted(cert.items()))+']\n'
Pproof='''def ps : List ℕ := 2 :: pData.map FastPrime.PCert.p
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma primeData_checked : FastPrime.checkPs [2] pData = true := by decide +kernel
lemma primes_sound : ∀ q ∈ ps, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · subst q; exact Nat.prime_two
  · exact FastPrime.checkPs_sound (known:=[2]) (rs:=pData)
      (fun z hz => by simp at hz; subst z; exact Nat.prime_two) primeData_checked q h
'''
lines=[];nd=0
for r in rows:
 ds=sorted({idx[n] for n,k in r['direct'] if not cheap(E,n,k)});nd+=len(ds)
 lines.append('  ⟨'+str(r['m'])+','+str(r['k'])+',['+', '.join(f'({a}, {b})' for a,b in r['fs'])+'],'+str(r['c'])+','+str(r['addCode'])+','+str(r['code'])+',['+', '.join(map(str,ds))+']⟩')
table='\ndef table : Array Row := #[\n'+',\n'.join(lines)+']\n'
tail=ss[ss.index('set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma table_checked'):];tail=tail.replace('table.all (checkRow ps table)','table.toList.all (checkRow ps table)').replace('table.any (fun','table.toList.any (fun')
output=prefix+body+Pdata+Pproof+table+tail;(p/f'lean/IndexedRange{lo}to{hi}.lean').write_text(output)
old=(p/'lean/LocalCheck.lean').read_text();head=old[:old.index('-- Credit: @yaosio; checker framework')].replace('import Mathlib.Tactic','import Mathlib.Tactic\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors',1);(p/f'lean/LocalIndexedRange{lo}to{hi}.lean').write_text(head+output[output.index('\n')+1:]);print('rows',len(rows),'pratt certificates',len(cert),'local deps',nd,'bytes',len(output.encode()))
