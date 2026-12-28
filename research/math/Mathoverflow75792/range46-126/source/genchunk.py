"""Separate compact claims from row certificates; binary-search claims; certify bounded batches."""
from pathlib import Path
import json,re,sys
p=Path('intcomplexity');lo,hi=map(int,sys.argv[1:3]);K=2*hi-1;batchsize=int(sys.argv[3]) if len(sys.argv)>3 else 32
s=(p/f'lean/IndexedRange{lo}to{hi}.lean').read_text();data=json.load(open(p/f'rows-{lo}-{hi}.json'));data.sort(key=lambda r:r['m'])
# Generic checked claims. Binary search requires no ordering hypothesis for soundness: success always has a witness.
a=s.index('structure Row where');b=s.index('/-- Base-1000 digits',a)
s=s[:a]+'''structure Claim where
  m : ℕ
  k : ℕ
  deriving DecidableEq

structure Row where
  m : ℕ
  k : ℕ
  fs : Factors
  c : ℕ
  addCode : ℕ
  code : ℕ

def seek (L : Array Claim) (m k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, l, h =>
    if l < h then
      let j := (l+h)/2
      match L[j]? with
      | none => false
      | some r =>
        if r.m = m then decide (k ≤ r.k)
        else if m < r.m then seek L m k f l j else seek L m k f (j+1) h
    else false

lemma seek_sound {L : Array Claim} {m k f l h : ℕ} (hc : seek L m k f l h = true) :
    ∃ r ∈ L.toList, r.m = m ∧ k ≤ r.k := by
  induction f generalizing l h with
  | zero => simp [seek] at hc
  | succ f ih =>
    unfold seek at hc
    split at hc
    · dsimp only at hc
      split at hc
      · simp at hc
      · rename_i r he
        split at hc
        · rename_i hm
          exact ⟨r,Array.mem_toList_iff.mpr (Array.mem_of_getElem? he),hm,of_decide_eq_true hc⟩
        · split at hc
          · exact ih hc
          · exact ih hc
    · simp at hc

def blocked (L : Array Claim) (m k : ℕ) : Bool :=
  cheap m k || seek L m k 32 0 L.size

def Below (L : List Claim) (M : ℕ) : Prop :=
  ∀ r ∈ L, r.m < M → ¬ Reachable r.m r.k

lemma blocked_sound {L : Array Claim} {M m k n : ℕ} (ih : Below L.toList M)
    (hm : m < M) (hk : k ≤ MAXK) (hc : blocked L m k = true)
    (hr : Reachable m n) : k < n := by
  by_contra! h
  simp only [blocked, Bool.or_eq_true] at hc
  rcases hc with hcheap | hw
  · exact cheap_sound hk hcheap (hr.le h)
  obtain ⟨r,hmem,he,hle⟩ := seek_sound hw
  subst m
  exact ih r hmem hm (hr.le (h.trans hle))

'''.replace('MAXK',str(K))+s[b:]
s=s.replace('(L : List Row) (m k : ℕ)','(L : Array Claim) (m k : ℕ)').replace('{L : List Row} {m k : ℕ} (ih : Below L m)','{L : Array Claim} {m k : ℕ} (ih : Below L.toList m)')
a=s.index('def localRows');b=s.index('def checkRow',a);s=s[:a]+s[b:]
s=s.replace('L : Array Row','L : Array Claim').replace('(localRows L r)','L').replace('(ihGlobal : Below L.toList r.m)','(ih : Below L.toList r.m)')
s=re.sub(r'  have ih : Below \(localRows L r\).*\n','',s);s=re.sub(r'  have ih : Below L r.m :=.*\n','',s)
a=s.index('lemma rows_sound');b=s.index('def pData',a)
s=s[:a]+'''def claimOf (r : Row) : Claim := ⟨r.m,r.k⟩

lemma rows_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : Array Claim} {rows : List Row}
    (hm : L.toList = rows.map claimOf)
    (hc : rows.all (checkRow primes L) = true) (M : ℕ) :
    Below L.toList M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro r h hr
    rw [hm] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact row_sound hp q (ih _ hr) (List.all_eq_true.mp hc q hq)

'''+s[b:]
a=s.index('def table : Array');s=s[:a]
# Separate certificate data into small definitions. Keep the compact bound claims available directly for binary search.
bs=[data[i:i+batchsize] for i in range(0,len(data),batchsize)];print('batches',len(bs))
for i,rows in enumerate(bs):
 s+=f'\ndef batch{i} : List Row := [\n'+',\n'.join('  ⟨'+str(r['m'])+','+str(r['k'])+',['+', '.join(f'({a},{b})' for a,b in r['fs'])+'],'+str(r['c'])+','+str(r['addCode'])+','+str(r['code'])+'⟩' for r in rows)+']\n'
 s+=f'def claims{i} : List Claim := ['+', '.join(f'⟨{r["m"]},{r["k"]}⟩' for r in rows)+']\n'
 s+=f'lemma claims_eq{i} : claims{i} = batch{i}.map claimOf := by decide +kernel\n'
s+='\ndef rows : List Row := '+' ++ '.join(f'batch{i}' for i in range(len(bs)))+'\ndef table : Array Claim := ('+' ++ '.join(f'claims{i}' for i in range(len(bs)))+').toArray\n'
s+='lemma table_eq : table.toList = rows.map claimOf := by\n  simp only [table, rows, List.toList_toArray, List.map_append, '+', '.join(f'claims_eq{i}' for i in range(len(bs)))+']\n'
for i in range(len(bs)):s+=f'\nset_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma batch_checked{i} : batch{i}.all (checkRow ps table) = true := by decide +kernel\n'
s+='\nlemma table_checked : rows.all (checkRow ps table) = true := by\n  simp only [rows,List.all_append,'+', '.join(f'batch_checked{i}' for i in range(len(bs)))+', Bool.and_self]\n'
s+=f'''
lemma covered : ∀ n : Fin {hi+1}, {lo} ≤ n.val →
    seek table (2^n.val) (2*n.val-1) 32 0 table.size = true := by decide +kernel

theorem all_range : ∀ n, {lo} ≤ n → n ≤ {hi} → ∀ k < 2*n, ¬ Reachable (2^n) k := by
  intro n hn hn' k hk hr
  have h := covered ⟨n, by omega⟩ hn
  obtain ⟨r,hm,he,hk'⟩ := seek_sound h
  change r.m = 2^n at he
  change 2*n-1 ≤ r.k at hk'
  have hh : ¬ Reachable r.m r.k := rows_sound primes_sound table_eq table_checked (r.m+1) r hm (by omega)
  rw [he] at hh
  exact hh (hr.le (by omega))

#print axioms all_range
end PowerTwoRange{lo}to{hi}
'''
s=s.replace('import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\n','import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors\n',1)
(p/f'lean/ChunkRange{lo}to{hi}.lean').write_text(s);old=(p/'lean/LocalCheck.lean').read_text();head=old[:old.index('-- Credit: @yaosio; checker framework')].replace('import Mathlib.Tactic','import Mathlib.Tactic\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors',1);(p/f'lean/LocalChunkRange{lo}to{hi}.lean').write_text(head+s[s.index('-- Credit:'):]);print('bytes',len(s.encode()))
