import Triples
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open Finset GridTriples
namespace GridDoubles

def span (c : Fin 3) : ℕ := if c = 0 then 3 else 4
def off1 (c : Fin 3) : ℕ := if c = 2 then 2 else 1
def off2 (c : Fin 3) : ℕ := if c = 2 then 3 else 2

private theorem offsets (c : Fin 3) : 0 < off1 c ∧ off1 c < off2 c ∧ off2 c < span c := by
  fin_cases c <;> decide

/-- The three gap patterns are `(t,t,t)`, `(t,t,2t)`, `(2t,t,t)`. -/
def rowSet {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ) (h : s+span c*t<m) :
    Finset (Grid m n) :=
  {(⟨s, by omega⟩,y),
   (⟨s+off1 c*t, by have ho := offsets c; have := Nat.mul_le_mul_right t (ho.2.1.le.trans ho.2.2.le); omega⟩,y),
   (⟨s+off2 c*t, by have ho := offsets c; have := Nat.mul_le_mul_right t ho.2.2.le; omega⟩,y),
   (⟨s+span c*t,h⟩,y)}

private def Params (m n : ℕ) : Finset (Fin n × (Σ _ : Fin 3, Σ _ : ℕ, ℕ)) :=
  univ ×ˢ (univ : Finset (Fin 3)).sigma (fun c => (Icc 1 (m/span c)).sigma (fun t => range (m-span c*t)))

private theorem mem_params_iff {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ) :
    (y,⟨c,⟨t,s⟩⟩) ∈ Params m n ↔ 0<t ∧ s+span c*t<m := by
  fin_cases c <;> simp [Params,span] <;> omega

private def rowMap {m n : ℕ} (p : (Params m n)) : Finset (Grid m n) :=
  rowSet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
    ((mem_params_iff _ _ _ _).mp p.2).2

def RowDoubles (m n : ℕ) : Finset (Finset (Grid m n)) :=
  (Params m n).attach.image rowMap

theorem mem_RowDoubles_iff {m n : ℕ} {Q : Finset (Grid m n)} :
    Q ∈ RowDoubles m n ↔ ∃ (y : Fin n) (c : Fin 3) (t s : ℕ)
      (_ht : 0<t) (h : s+span c*t<m), rowSet y c t s h = Q := by
  constructor
  · intro h
    obtain ⟨⟨⟨y,c,t,s⟩,hp⟩,_,he⟩ := mem_image.mp h
    refine ⟨y,c,t,s,(mem_params_iff _ _ _ _).mp hp |>.1, (mem_params_iff _ _ _ _).mp hp |>.2,he⟩
  · rintro ⟨y,c,t,s,ht,hs,rfl⟩
    exact mem_image.mpr ⟨⟨(y,⟨c,⟨t,s⟩⟩),(mem_params_iff _ _ _ _).mpr ⟨ht,hs⟩⟩,mem_attach _ _,rfl⟩

private theorem sorted_four {a b c d : ℕ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    ({a,b,c,d} : Finset ℕ).sort = [a,b,c,d] := by
  have hn : ([a,b,c,d] : List ℕ).Nodup := by simp [ne_of_lt hab,ne_of_lt hbc,ne_of_lt hcd,
    ne_of_lt (hab.trans hbc),ne_of_lt (hbc.trans hcd),ne_of_lt (hab.trans (hbc.trans hcd))]
  have hp : ([a,b,c,d] : List ℕ).Pairwise (· ≤ ·) := by simp; omega
  simpa using (List.toFinset_sort (r := (· ≤ ·)) hn).mpr hp

private theorem rowSet_coords {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ) (h : s+span c*t<m) :
    (rowSet y c t s h).image (fun p : Grid m n => p.1.val) =
      {s,s+off1 c*t,s+off2 c*t,s+span c*t} := by
  simp [rowSet, image_insert]

private theorem rowSet_sort {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ)
    (ht : 0<t) (h : s+span c*t<m) :
    ((rowSet y c t s h).image (fun p : Grid m n => p.1.val)).sort =
      [s,s+off1 c*t,s+off2 c*t,s+span c*t] := by
  rw [rowSet_coords]
  apply sorted_four <;> fin_cases c <;> simp [off1,off2,span] <;> omega

private theorem rowSet_unique {m n : ℕ} (y y' : Fin n) (c c' : Fin 3) (t t' s s' : ℕ)
    (ht : 0<t) (ht' : 0<t') (h : s+span c*t<m) (h' : s'+span c'*t'<m)
    (he : rowSet y c t s h = rowSet y' c' t' s' h') :
    y=y' ∧ c=c' ∧ t=t' ∧ s=s' := by
  have hmem : ((⟨s, by omega⟩,y) : Grid m n) ∈ rowSet y' c' t' s' h' := by rw [← he]; simp [rowSet]
  have hy : y=y' := by
    simp only [rowSet, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hh|hh|hh|hh <;> exact hh.2
  have heq := congrArg (fun Q : Finset (Grid m n) => (Q.image (fun p => p.1.val)).sort) he
  rw [rowSet_sort y c t s ht h, rowSet_sort y' c' t' s' ht' h'] at heq
  simp only [List.cons.injEq, and_true] at heq
  refine ⟨hy,?_⟩
  fin_cases c <;> fin_cases c' <;> simp [off1,off2,span] at heq ⊢ <;> omega

theorem card_RowDoubles (m n : ℕ) : (RowDoubles m n).card = n*(T m 3+2*T m 4) := by
  have inj : Function.Injective (rowMap (m := m) (n := n)) := by
    rintro ⟨⟨y,c,t,s⟩,hp⟩ ⟨⟨y',c',t',s'⟩,hp'⟩ h
    have ht := (mem_params_iff _ _ _ _).mp hp
    have ht' := (mem_params_iff _ _ _ _).mp hp'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := rowSet_unique y y' c c' t t' s s' ht.1 ht'.1 ht.2 ht'.2 h
    rfl
  rw [RowDoubles,card_image_of_injective _ inj,card_attach]
  simp [Params, card_sigma,T, Fin.sum_univ_three,span]
  omega

#print axioms mem_RowDoubles_iff
#print axioms card_RowDoubles
end GridDoubles
