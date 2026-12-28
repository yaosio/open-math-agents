"""Prepared cyclic-vector certificate. Precompute/deduplicate group projections once and prove their correspondence before checking every cost pair."""
from pathlib import Path
import json,sys,math,functools,re
p=Path('intcomplexity');m,B=map(int,sys.argv[1:3]);e=0;q=m
while q%3==0:q//=3;e+=1
assert q==1;w=40;D=json.load(open(p/f'periodic-{m}-{B}.json'));S=D['small'];C=D['C']
def U(k):
 if k<B:return S[k]
 q,j=divmod(k-B,3);return [x*3**q for x in C[j]]
def masked(a):return [0 if a>=3 and x<=3*y else x for x,y in zip(U(a),U(a-3) if a>=3 else [0]*m)]
groups=[[3**v*pow(2,j,3**(e-v)) for j in range(2*3**(e-v-1))] for v in range(e)]
s=(p/'lean/PreparedGroups.lean').read_text();s='\n'.join(l for l in s.splitlines() if not l.startswith('#print'))+'\n';t=(p/'lean/PeriodicMasked.lean').read_text();s+='\n'.join(l for l in t.splitlines() if not l.startswith('import ') and not l.startswith('#print'))+'\n';t=(p/f'lean/PackedPeriodic{m}B{B}.lean').read_text();t=t[t.index('namespace PackedPeriodic'):t.index('set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma cb0_0')];s+=t
# Share vectors (including scalar multiples) across group tables.
vecs={};norms={};gds={};pds={};Vdefs=[];Gdefs=[];Pdefs=[]
def vdef(row):
 key=tuple(row)
 if key in vecs:return vecs[key]
 n=f'v{len(vecs)}';vecs[key]=n
 g=functools.reduce(math.gcd,key,0) or 1
 norm=tuple(x//g for x in key)
 if norm in norms:
  gn,vn=norms[norm]
  if g%gn==0:
   Vdefs.append(f'def {n} : PackedVec.Vec {w} := PackedVec.make {w} ({vn}.vals.map fun x => {g//gn}*x)\n');return n
 Vdefs.append(f'def {n} : PackedVec.Vec {w} := PackedVec.make {w} ['+', '.join(map(str,key))+']\n');norms[norm]=(g,n);return n

def gdef(row):
 key=tuple(row)
 if key in gds:return gds[key]
 n=f'gd{len(gds)}';gds[key]=n;raw=vdef(row);gs=[vdef([row[r] for r in g]) for g in groups]
 Gdefs.append(f'set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\ndef {n} : PreparedGroups.GData {w} {e} := ⟨{raw},#['+', '.join(gs)+'],by decide +kernel⟩\n');return n

def pdef(row):
 key=tuple(row)
 if key in pds:return pds[key]
 n=f'pd{len(pds)}';pds[key]=n;g=gdef(row);ps=[];zz=vdef([])
 for v in range(e):
  z=[row[r] for r in groups[v]];p=[]
  for t in range(e):
   if t<v:p.append(zz);continue
   l=len(groups[t]);p.append(vdef([max(z[j::l]) for j in range(l)]))
  ps.append('#['+', '.join(p)+']')
 Pdefs.append(f'set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\ndef {n} : PreparedGroups.PData {w} {e} := ⟨{g},#['+', '.join(ps)+'],by decide +kernel⟩\n');return n

gs={k:gdef(U(k)) for k in range(2*B+5)};ps={k:pdef(U(k)) for k in range(B+3)};ms={k:pdef(masked(k)) for k in range(B+3)}
print('vectors',len(vecs),'groups',len(gds),'projections',len(pds),'data bytes',sum(map(len,Vdefs+Gdefs+Pdefs)),flush=True)
s+='\n'+''.join(Vdefs)+''.join(Gdefs)+''.join(Pdefs)
s+=f'\nlemma checked_raw_zero : ∀ r : Fin {m}, U {B} table 0 r.val=0 := by decide +kernel\n'
for k,g in gs.items():s+=f'set_option maxRecDepth 24000 in\nlemma req{k} : {g}.raw.vals = row {k} := by decide +kernel\n'
for k,v in ps.items():s+=f'lemma peq{k} : {v}.group.raw.vals = row {k} := req{k}\n'
for k,v in ms.items():s+=f'set_option maxRecDepth 24000 in\nlemma meq{k} : {v}.group.raw.vals = maskedRow {k} {B+3} := by decide +kernel\n'
s+=f'''lemma masked_low {{a b : ℕ}} (h : a+b<{B+3}) : maskedRow a b=row a := by
  unfold maskedRow
  rw [if_neg (by omega : ¬ ({B+3}≤a+b ∧ 3≤a))]
lemma masked_high {{a b : ℕ}} (h : {B+3}≤a+b) : maskedRow a b=maskedRow a {B+3} := by
  unfold maskedRow
  by_cases h3 : 3≤a
  · rw [if_pos ⟨h,h3⟩,if_pos ⟨by omega,h3⟩]
  · rw [if_neg (by omega : ¬ ({B+3}≤a+b ∧ 3≤a)),if_neg (by omega : ¬ ({B+3}≤a+{B+3} ∧ 3≤a))]

lemma prepared_cost {{a b : ℕ}} (A B : PreparedGroups.PData {w} {e}) (C : PreparedGroups.GData {w} {e})
    (ha : A.group.raw.vals=maskedRow a b) (hb : B.group.raw.vals=maskedRow b a) (hc : C.raw.vals=row (a+b))
    (h : (PackedVec.addCheck A.group.raw B.group.raw C.raw && PreparedGroups.preparedGroupCheck A B C)=true) :
    checkCosts a b=true := by
  simp only [Bool.and_eq_true] at h
  have h₁ := PackedVec.addCheck_implies _ _ _ h.1
  have h₂ := PreparedGroups.preparedGroupCheck_implies _ _ _ h.2
  rw [ha,hb,hc] at h₁ h₂
  simpa only [checkCosts,Bool.and_eq_true] using And.intro h₁ h₂
'''
# Override default checkCosts width to w to match prepared checker. Existing soundness proof has width literal inferred by hc.
s=s.replace('addCheck 64 A B C && groupCheck 64','addCheck '+str(w)+' A B C && groupCheck '+str(w))
for a in range(1,B+3):
 for b in range(a,B+3):
  h=a+b>=B+3;aa,bb= (ms[a],ms[b]) if h else (ps[a],ps[b]);g=gs[a+b];ha=f'(meq{a}.trans (masked_high (a:={a}) (b:={b}) (by decide)).symm)' if h else f'(peq{a}.trans (masked_low (a:={a}) (b:={b}) (by decide)).symm)';hb=f'(meq{b}.trans (masked_high (a:={b}) (b:={a}) (by decide)).symm)' if h else f'(peq{b}.trans (masked_low (a:={b}) (b:={a}) (by decide)).symm)';s+=f'set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma cb{a}_{b} : checkCosts {a} {b}=true := prepared_cost {aa} {bb} {g} {ha} {hb} req{a+b} (by decide +kernel)\n'
 s+=f'#check cb{a}_{B+2}\n'
s+=f'\nlemma allCosts : ∀ a b, 1≤a → a≤b → b≤{B+2} → checkCosts a b=true := by\n  intro a b h1 ha hb\n  interval_cases a\n'
for a in range(1,B+3):s+='  · interval_cases b\n'+''.join(f'    · exact cb{a}_{b}\n' for b in range(a,B+3))
s+=f'''lemma small : PeriodicMasked.Small {m} {B} table := by
  intro a b r s hab hb hr hs h₁ h₂ hd₁ hd₂
  by_cases h0 : a=0
  · subst a
    have hz := checked_raw_zero ⟨r,hr⟩
    omega
  exact checkCosts_sound (allCosts a b (by omega) hab hb) hr hs h₁ h₂ hd₁ hd₂

theorem bound {{n k : ℕ}} (h : PeriodicMasked.Reachable n k) : n≤U {B} table k (n%{m}) :=
  PeriodicMasked.bound small (by decide) (by decide) h
#print axioms bound
end PackedPeriodic
'''
(p/f'lean/PreparedPeriodic{m}B{B}.lean').write_text(s);print('total bytes',len(s.encode()))
