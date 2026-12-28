import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic

/-! Exact LTS rules, copied from statements/sylver-coinage-16.lean
(@thatoneguy006). The following formalizes the classical Hutchings
two-generator ender argument, not the unsolved full opening 16. -/
namespace OMA.S_sylver_coinage_16
def Legal (S : Finset ℕ) (n : ℕ) : Prop := 0 < n ∧ n ∉ AddSubmonoid.closure (S : Set ℕ)
mutual
inductive Win : Finset ℕ → Prop
  | intro (S : Finset ℕ) (n : ℕ) : Legal S n → n ≠ 1 → Lose (insert n S) → Win S
inductive Lose : Finset ℕ → Prop
  | intro (S : Finset ℕ) : (∀ n, Legal S n → n ≠ 1 → Win (insert n S)) → Lose S
end

namespace QuietEnd
open Finset
abbrev C (S : Finset ℕ) := AddSubmonoid.closure (S : Set ℕ)

theorem old_subset (S : Finset ℕ) (n : ℕ) : C S ≤ C (insert n S) := by
  apply AddSubmonoid.closure_le.mpr
  intro x hx
  exact AddSubmonoid.subset_closure (by simpa using Or.inr hx : x ∈ (↑(insert n S) : Set ℕ))

theorem new_mem (S : Finset ℕ) (n : ℕ) : n ∈ C (insert n S) :=
  AddSubmonoid.subset_closure (by simp)

theorem same_insert {S T : Finset ℕ} (h : C S = C T) (n : ℕ) :
    C (insert n S) = C (insert n T) := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact new_mem T _
    · apply old_subset T n
      rw [← h]
      exact AddSubmonoid.subset_closure hx
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact new_mem S _
    · apply old_subset S n
      rw [h]
      exact AddSubmonoid.subset_closure hx

theorem redundant_insert {S : Finset ℕ} {n : ℕ} (h : n ∈ C S) :
    C (insert n S) = C S := by
  apply le_antisymm _ (old_subset S n)
  apply AddSubmonoid.closure_le.mpr
  intro x hx
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx
  rcases hx with rfl | hx
  · exact h
  · exact AddSubmonoid.subset_closure hx

private def mw (S : Finset ℕ) (_ : Win S) : Prop :=
  ∀ T : Finset ℕ, C S = C T → Win T
private def ml (S : Finset ℕ) (_ : Lose S) : Prop :=
  ∀ T : Finset ℕ, C S = C T → Lose T

private theorem wm (S : Finset ℕ) (n : ℕ) (h : Legal S n) (h1 : n ≠ 1)
    (hl : Lose (insert n S)) (ih : ml (insert n S) hl) :
    mw S (Win.intro S n h h1 hl) := by
  intro T he
  apply Win.intro T n _ h1 (ih (insert n T) (same_insert he n))
  exact ⟨h.1, by change n ∉ C T; rw [← he]; exact h.2⟩

private theorem lm (S : Finset ℕ)
    (h : ∀ n, Legal S n → n ≠ 1 → Win (insert n S))
    (ih : ∀ n hn h1, mw (insert n S) (h n hn h1)) :
    ml S (Lose.intro S h) := by
  intro T he
  apply Lose.intro T
  intro n hn h1
  have ho : Legal S n := ⟨hn.1, by change n ∉ C S; rw [he]; exact hn.2⟩
  exact ih n ho h1 (insert n T) (same_insert he n)

theorem win_transfer {S T : Finset ℕ} (h : C S = C T) (hw : Win S) : Win T :=
  Win.rec (motive_1 := mw) (motive_2 := ml) wm lm hw T h

theorem lose_transfer {S T : Finset ℕ} (h : C S = C T) (hl : Lose S) : Lose T :=
  Lose.rec (motive_1 := mw) (motive_2 := ml) wm lm hl T h

/-- Totality at a finite-complement position; count its bounded legal moves. -/
theorem finite_total (B : ℕ) (S : Finset ℕ) (hb : ∀ k > B, k ∈ C S) :
    Win S ∨ Lose S := by
  classical
  let gaps (T : Finset ℕ) := (range (B+1)).filter (Legal T)
  have decrease (T : Finset ℕ) (n : ℕ) (hn : Legal T n) (ht : ∀ k > B, k ∈ C T) :
      (gaps (insert n T)).card < (gaps T).card := by
    have hnB : n ≤ B := by by_contra! h; exact hn.2 (ht n h)
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨?_,?_⟩
    · intro k hk
      have hh := mem_filter.mp hk
      exact mem_filter.mpr ⟨hh.1, hh.2.1, fun hm => hh.2.2 (old_subset T n hm)⟩
    · intro he
      have hmem : n ∈ gaps T := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
      have hbad : n ∈ gaps (insert n T) := he.symm ▸ hmem
      exact (mem_filter.mp hbad).2.2 (new_mem T n)
  have main : ∀ d : ℕ, ∀ T : Finset ℕ, (gaps T).card = d →
      (∀ k > B, k ∈ C T) → Win T ∨ Lose T := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro T hd ht
      by_cases hw : ∃ n, Legal T n ∧ n ≠ 1 ∧ Lose (insert n T)
      · obtain ⟨n,hn,h1,hl⟩ := hw
        exact Or.inl (Win.intro T n hn h1 hl)
      · right
        apply Lose.intro T
        intro n hn h1
        have hlt := decrease T n hn ht
        rw [hd] at hlt
        rcases ih _ hlt (insert n T) rfl (fun k hk => old_subset T n (ht k hk)) with h | h
        · exact h
        · exact False.elim (hw ⟨n,hn,h1,h⟩)
  exact main _ S rfl hb

/-- The classical ender strategy-stealing lemma in exact game semantics.
A greatest gap t > 1 which is eliminated by every other safe legal move
is enough to force a win, without identifying the winning move. -/
theorem ender_win {S : Finset ℕ} {t : ℕ} (ht : 1 < t) (hlegal : Legal S t)
    (hmax : ∀ k > t, k ∈ C S)
    (hend : ∀ n, Legal S n → n ≠ 1 → n ≠ t → t ∈ C (insert n S)) :
    Win S := by
  have hfin : ∀ k > t, k ∈ C (insert t S) := fun k hk => old_subset S t (hmax k hk)
  rcases finite_total t (insert t S) hfin with hw | hl
  · cases hw with
    | intro _ u hu hu1 hul =>
      have hlegalu : Legal S u := ⟨hu.1, fun h => hu.2 (old_subset S t h)⟩
      have hut : u ≠ t := fun h => hu.2 (h ▸ new_mem S t)
      have he : C (insert u (insert t S)) = C (insert u S) := by
        rw [insert_comm]
        exact redundant_insert (hend u hlegalu hu1 hut)
      exact Win.intro S u hlegalu hu1 (lose_transfer he hul)
  · exact Win.intro S t hlegal (by omega) hl

/-- A canonical Bezout representation: the first coefficient lies in [0,n). -/
theorem canonical_int {m n : ℕ} (hn : 0 < n) (hc : m.Coprime n) (k : ℤ) :
    ∃ a b : ℤ, 0 ≤ a ∧ a < (n : ℤ) ∧ k = (m : ℤ)*a+(n : ℤ)*b := by
  have hbez := Int.gcd_eq_gcd_ab (m:ℤ) (n:ℤ)
  have hgc : (Int.gcd (m:ℤ) (n:ℤ)) = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
  rw [hgc] at hbez
  norm_num at hbez
  let x := k * Int.gcdA (m:ℤ) (n:ℤ)
  let y := k * Int.gcdB (m:ℤ) (n:ℤ)
  have hxy : k = (m:ℤ)*x+(n:ℤ)*y := by
    dsimp [x,y]
    linear_combination k * hbez
  let a := x % (n:ℤ)
  let b := y+(m:ℤ)*(x/(n:ℤ))
  have hnz : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨a,b,Int.emod_nonneg _ hnz,Int.emod_lt_of_pos _ (by exact_mod_cast hn),?_⟩
  have hx := Int.mul_ediv_add_emod x (n:ℤ)
  dsimp [a,b]
  calc
    k = (m:ℤ)*x+(n:ℤ)*y := hxy
    _ = (m:ℤ)*((n:ℤ)*(x/(n:ℤ))+x%(n:ℤ))+(n:ℤ)*y := by rw [hx]
    _ = _ := by ring

theorem int_repr_mem {m n k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (k:ℤ) = (m:ℤ)*a+(n:ℤ)*b) : k ∈ C {m,n} := by
  simp only [C,Finset.coe_insert,Finset.coe_singleton]
  apply (AddSubmonoid.mem_closure_pair m n k).mpr
  refine ⟨a.toNat,b.toNat,?_⟩
  simp only [nsmul_eq_mul]
  apply Nat.cast_inj (R:=ℤ).mp
  push_cast
  rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  linarith [he]

/-- Antisymmetry of gaps of a coprime pair. -/
theorem pair_complement {m n k : ℕ} (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n)
    (hk : k ≤ m*n-m-n) (hgap : k ∉ C {m,n}) :
    m*n-m-n-k ∈ C {m,n} := by
  obtain ⟨a,b,ha,han,he⟩ := canonical_int (by omega : 0<n) hc (k:ℤ)
  have hb : b < 0 := by
    by_contra! h
    exact hgap (int_repr_mem ha h he)
  have hmn : m+n ≤ m*n := Nat.add_le_mul (by omega) (by omega)
  have hcast : ((m*n-m-n-k:ℕ):ℤ) = (m:ℤ)*n-m-n-k := by
    push_cast [Nat.cast_sub (by omega : k ≤ m*n-m-n),Nat.cast_sub (by omega : n ≤ m*n-m),
      Nat.cast_sub (by omega : m ≤ m*n)]
    ring
  apply int_repr_mem (a := (n:ℤ)-1-a) (b := -1-b)
  · omega
  · omega
  · rw [hcast]
    linarith only [he, show (m:ℤ)*((n:ℤ)-1-a)+(n:ℤ)*(-1-b) =
        (m:ℤ)*n-m-n-((m:ℤ)*a+(n:ℤ)*b) by ring]

/-- Classical Hutchings consequence: every coprime pair with Frobenius gap
greater than 1 is a winning position for the next player. -/
theorem coprime_pair_win {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n)
    (ht : 1 < m*n-m-n) : Win {m,n} := by
  let t := m*n-m-n
  have hf := frobeniusNumber_iff.mp (frobeniusNumber_pair hc hm hn)
  have hf' : t ∉ C {m,n} ∧ ∀ k > t, k ∈ C {m,n} := by
    simpa [t,C,Finset.coe_insert,Finset.coe_singleton] using hf
  apply ender_win ht ⟨by omega, hf'.1⟩ hf'.2
  intro u hu hu1 hut
  have hu_le : u ≤ t := by by_contra! h; exact hu.2 (hf'.2 u h)
  have hcomp := pair_complement hm hn hc hu_le hu.2
  have hm' : t-u ∈ C (insert u ({m,n}:Finset ℕ)) := old_subset _ _ hcomp
  have hu' := new_mem ({m,n}:Finset ℕ) u
  have hsum := (C (insert u ({m,n}:Finset ℕ))).add_mem hu' hm'
  simpa [Nat.add_sub_of_le hu_le] using hsum

theorem opening16_odd (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    Win {16,n} := by
  have hc : Nat.Coprime 16 n := by
    rw [show (16:ℕ)=2^4 by decide, Nat.coprime_pow_left_iff (by decide : 0 < 4)]
    exact Nat.coprime_two_left.mpr ho
  apply coprime_pair_win (by decide) (by omega) hc
  omega


/-- Every legal move strictly enlarges the generated numerical monoid. -/
theorem strict_move {S : Finset ℕ} {n : ℕ} (h : Legal S n) :
    C S < C (insert n S) := by
  apply lt_of_le_of_ne (old_subset S n)
  intro he
  apply h.2
  change n ∈ C S
  rw [he]
  exact new_mem S n

/-- The actual game is well-founded, even with infinitely many legal moves.
Mathlib's Noetherianity of ℕ as an ℕ-module supplies the ascending-chain
condition on additive submonoids of ℕ. -/
theorem move_wellFounded :
    WellFounded (fun T S : Finset ℕ => C S < C T) := by
  let e : AddSubmonoid ℕ ≃o Submodule ℕ ℕ := AddSubmonoid.toNatSubmodule
  have wf := (isNoetherian_iff (R:=ℕ) (M:=ℕ)).mp inferInstance
  exact Subrelation.wf (fun h => (e.lt_iff_lt).mpr h) (InvImage.wf (fun S : Finset ℕ => e (C S)) wf)

/-- Totality for the whole game, no hypothesis of finite complement. -/
theorem total (S : Finset ℕ) : Win S ∨ Lose S := by
  induction S using move_wellFounded.induction with
  | h S ih =>
    by_cases h : ∃ n, Legal S n ∧ n ≠ 1 ∧ Lose (insert n S)
    · obtain ⟨n,hn,h1,hl⟩ := h
      exact Or.inl (Win.intro S n hn h1 hl)
    · right
      apply Lose.intro S
      intro n hn h1
      rcases ih (insert n S) (strict_move hn) with hw | hl
      · exact hw
      · exact False.elim (h ⟨n,hn,h1,hl⟩)

/-- A winning and losing proof cannot coexist. -/
theorem disjoint (S : Finset ℕ) : Win S → Lose S → False := by
  induction S using move_wellFounded.induction with
  | h S ih =>
    intro hw hl
    cases hw with
    | intro _ n hn h1 hln =>
      cases hl with
      | intro _ h =>
        exact ih (insert n S) (strict_move hn) (h n hn h1) hln

/-- A closed two-move strategy invariant proves every position satisfying it
losing. This applies to unbounded reply sets as well as finite ones.
No quantitative bound or truncation of the game is required. -/
theorem closed_reply_strategy (Good : Finset ℕ → Prop)
    (reply : ∀ S, Good S → ∀ n, Legal S n → n ≠ 1 →
      ∃ m, Legal (insert n S) m ∧ m ≠ 1 ∧ Good (insert m (insert n S))) :
    ∀ S, Good S → Lose S := by
  intro S
  induction S using move_wellFounded.induction with
  | h S ih =>
    intro hs
    apply Lose.intro S
    intro n hn h1
    obtain ⟨m,hm,hm1,hgood⟩ := reply S hs n hn h1
    apply Win.intro (insert n S) m hm hm1
    exact ih (insert m (insert n S)) ((strict_move hn).trans (strict_move hm)) hgood

/-- The outcome of a position, exactly one of Win and Lose. -/
theorem win_iff_not_lose (S : Finset ℕ) : Win S ↔ ¬ Lose S := by
  refine ⟨disjoint S,?_⟩
  intro h
  rcases total S with hw | hl
  · exact hw
  · exact (h hl).elim

/-- A symmetric numerical semigroup, described by its greatest gap. -/
def Symmetric (S : Finset ℕ) (F : ℕ) : Prop :=
  F ∉ C S ∧ (∀ z > F, z ∈ C S) ∧
    (∀ z ≤ F, z ∉ C S → F-z ∈ C S)

theorem pair_symmetric {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n) :
    Symmetric {m,n} (m*n-m-n) := by
  have hf := frobeniusNumber_iff.mp (frobeniusNumber_pair hc hm hn)
  have h : m*n-m-n ∉ C {m,n} ∧ ∀ k > m*n-m-n, k ∈ C {m,n} := by
    simpa [C,Finset.coe_insert,Finset.coe_singleton] using hf
  exact ⟨h.1,h.2,fun _ hz hg => pair_complement hm hn hc hz hg⟩

def glued (S : Finset ℕ) (d n : ℕ) : Finset ℕ := insert n (S.image (d*·))

theorem glue_scaled_mem {S : Finset ℕ} {d n b : ℕ} (hb : b ∈ C S) :
    d*b ∈ C (glued S d n) := by
  induction hb using AddSubmonoid.closure_induction with
  | mem x hx =>
    apply AddSubmonoid.subset_closure
    change d*x ∈ glued S d n
    exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,rfl⟩)
  | zero => simpa using (C (glued S d n)).zero_mem
  | add x y hx hy ihx ihy =>
    rw [mul_add]
    exact (C (glued S d n)).add_mem ihx ihy

theorem glue_n_mem (S : Finset ℕ) (d n : ℕ) : n ∈ C (glued S d n) :=
  new_mem (S.image (d*·)) n

theorem glue_repr {S : Finset ℕ} {d n z : ℕ} :
    z ∈ C (glued S d n) ↔ ∃ a b : ℕ, b ∈ C S ∧ z=d*b+n*a := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      change x ∈ glued S d n at hx
      rw [glued,mem_insert] at hx
      rcases hx with rfl | hx
      · exact ⟨1,0,(C S).zero_mem,by simp⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact ⟨0,y,AddSubmonoid.subset_closure hy,by simp⟩
    | zero => exact ⟨0,0,(C S).zero_mem,by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a,b,hb,he⟩ := ihx
      obtain ⟨c,e,he',hf⟩ := ihy
      exact ⟨a+c,b+e,(C S).add_mem hb he',by rw [he,hf]; ring⟩
  · rintro ⟨a,b,hb,rfl⟩
    apply (C (glued S d n)).add_mem (glue_scaled_mem hb)
    simpa [nsmul_eq_mul,mul_comm] using (C (glued S d n)).nsmul_mem (glue_n_mem S d n) a

/-- Uniqueness of the canonical coefficient of n modulo d. -/
theorem canonical_unique {d n : ℕ} (hd : 0 < d) (hc : n.Coprime d)
    {a b c e : ℤ} (ha : 0 ≤ a) (hac : a < (d:ℤ)) (hc0 : 0 ≤ c) (hcc : c < (d:ℤ))
    (he : (n:ℤ)*a+(d:ℤ)*b=(n:ℤ)*c+(d:ℤ)*e) :
    a=c ∧ b=e := by
  have hbez := Int.gcd_eq_gcd_ab (n:ℤ) (d:ℤ)
  have hgc : Int.gcd (n:ℤ) (d:ℤ)=1 := by simpa [Int.gcd] using hc.gcd_eq_one
  rw [hgc] at hbez
  norm_num at hbez
  have hdiv : (d:ℤ) ∣ a-c := by
    refine ⟨Int.gcdA (n:ℤ) (d:ℤ)*(e-b)+Int.gcdB (n:ℤ) (d:ℤ)*(a-c),?_⟩
    linear_combination (a-c)*hbez + Int.gcdA (n:ℤ) (d:ℤ)*he
  have hae : a=c := by
    by_cases h : 0 ≤ a-c
    · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt h (by omega : a-c<(d:ℤ)) hdiv
      omega
    · have hd' : (d:ℤ) ∣ c-a := by
        simpa only [neg_sub] using Int.dvd_neg.mpr hdiv
      have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤c-a)
        (by omega : c-a<(d:ℤ)) hd'
      omega
  refine ⟨hae,?_⟩
  rw [hae] at he
  have hmul : (d:ℤ)*b=(d:ℤ)*e := by linarith only [he]
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') hmul

def Zmem (S : Finset ℕ) (b : ℤ) : Prop := ∃ k : ℕ, (k:ℤ)=b ∧ k∈C S

/-- The canonical representation of z lies in the glued semigroup iff its
second coefficient lies in the original one, provided n already lies there. -/
theorem glue_canonical {S : Finset ℕ} {d n z : ℕ} (hd : 0 < d) (hc : n.Coprime d)
    (hnS : n∈C S) {a b : ℤ} (ha : 0≤a) (ha' : a<(d:ℤ))
    (he : (z:ℤ)=(n:ℤ)*a+(d:ℤ)*b) :
    z∈C (glued S d n) ↔ Zmem S b := by
  constructor
  · intro hz
    obtain ⟨A,B,hB,hz'⟩ := glue_repr.mp hz
    let u := A % d
    let v := B+n*(A/d)
    have hu : u<d := Nat.mod_lt _ hd
    have hv : v∈C S := by
      apply (C S).add_mem hB
      simpa [nsmul_eq_mul,mul_comm] using (C S).nsmul_mem hnS (A/d)
    have he' : z = n*u+d*v := by
      have h := Nat.mod_add_div A d
      dsimp [u,v]
      rw [hz']
      nlinarith only [congrArg (fun x : ℕ => n*x) h]
    have he'' : (z:ℤ)=(n:ℤ)*(u:ℤ)+(d:ℤ)*(v:ℤ) := by exact_mod_cast he'
    have huniq := canonical_unique hd hc ha ha' (Int.natCast_nonneg u)
      (by exact_mod_cast hu) (he.symm.trans he'')
    exact ⟨v,huniq.2.symm,hv⟩
  · rintro ⟨B,hB,hBS⟩
    have hA : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha
    have h : z=d*B+n*a.toNat := by
      apply Nat.cast_inj (R:=ℤ).mp
      push_cast
      rw [hB,hA,he]
      ring
    exact glue_repr.mpr ⟨a.toNat,B,hBS,h⟩

/-- A standard gluing form of the Quiet End theorem (attributed to the
classical Sylver coinage literature): symmetry is preserved on adjoining
a coprime n to a scaled semigroup, when n belongs to its unscaled version. -/
theorem glued_symmetric {S : Finset ℕ} {F d n : ℕ} (hs : Symmetric S F)
    (hd : 0<d) (hc : n.Coprime d) (hnS : n∈C S) :
    Symmetric (glued S d n) (d*F+(d-1)*n) := by
  let G := d*F+(d-1)*n
  have hd' : (0:ℤ)<d := by exact_mod_cast hd
  have hG : (G:ℤ)=(d:ℤ)*F+((d:ℤ)-1)*n := by
    dsimp [G]
    push_cast [Nat.cast_sub (by omega : 1≤d)]
    ring
  have hGgap : G∉C (glued S d n) := by
    intro h
    have hz := (glue_canonical hd hc hnS (a := (d:ℤ)-1) (b := (F:ℤ))
      (by omega) (by omega) (by rw [hG]; ring)).mp h
    obtain ⟨z,hz,hzS⟩ := hz
    have : z=F := by exact_mod_cast hz
    exact hs.1 (this ▸ hzS)
  have above : ∀ z>G, z∈C (glued S d n) := by
    intro z hz
    obtain ⟨a,b,ha,ha',he⟩ := canonical_int hd hc (z:ℤ)
    have hb : (F:ℤ)<b := by
      by_contra! h
      have h1 := mul_le_mul_of_nonneg_left h (show (0:ℤ)≤d by omega)
      have h2 := mul_le_mul_of_nonneg_left (show a≤(d:ℤ)-1 by omega) (show (0:ℤ)≤n by positivity)
      have h3 : (G:ℤ)<z := by exact_mod_cast hz
      linarith only [hG,he,h1,h2,h3]
    have hb0 : 0≤b := by omega
    apply (glue_canonical hd hc hnS ha ha' he).mpr
    refine ⟨b.toNat,Int.toNat_of_nonneg hb0,hs.2.1 _ ?_⟩
    have hh := Int.toNat_of_nonneg hb0
    omega
  refine ⟨hGgap,above,?_⟩
  intro z hz hzg
  obtain ⟨a,b,ha,ha',he⟩ := canonical_int hd hc (z:ℤ)
  have hzmem : ¬ Zmem S b := fun h => hzg ((glue_canonical hd hc hnS ha ha' he).mpr h)
  have hcomp : Zmem S ((F:ℤ)-b) := by
    by_cases hb : b<0
    · have h0 : 0≤(F:ℤ)-b := by omega
      refine ⟨((F:ℤ)-b).toNat,Int.toNat_of_nonneg h0,hs.2.1 _ ?_⟩
      have h := Int.toNat_of_nonneg h0
      omega
    · have hb0 : 0≤b := by omega
      have hbc := Int.toNat_of_nonneg hb0
      have hle : b.toNat≤F := by
        by_contra! h
        exact hzmem ⟨b.toNat,hbc,hs.2.1 _ h⟩
      have hbg : b.toNat∉C S := fun h => hzmem ⟨b.toNat,hbc,h⟩
      refine ⟨F-b.toNat,?_,hs.2.2 _ hle hbg⟩
      rw [Nat.cast_sub hle,hbc]
  apply (glue_canonical hd hc hnS (a := (d:ℤ)-1-a) (b := (F:ℤ)-b)
    (by omega) (by omega) ?_).mpr hcomp
  rw [Nat.cast_sub hz,hG,he]
  ring

theorem symmetric_win {S : Finset ℕ} {F : ℕ} (hs : Symmetric S F) (hF : 1<F) : Win S := by
  apply ender_win hF ⟨by omega,hs.1⟩ hs.2.1
  intro n hn hn1 hnF
  have hnle : n≤F := by by_contra! h; exact hn.2 (hs.2.1 n h)
  have hcomp := old_subset S n (hs.2.2 n hnle hn.2)
  have hsum := (C (insert n S)).add_mem (new_mem S n) hcomp
  simpa [Nat.add_sub_of_le hnle] using hsum

/-- All sufficiently large coprime replies to a scaled symmetric position
are losing, without examining any individual reply. -/
theorem glued_win {S : Finset ℕ} {F d n : ℕ} (hs : Symmetric S F) (hd : 0<d)
    (hc : n.Coprime d) (hnS : n∈C S) (hF : 1<d*F+(d-1)*n) :
    Win (glued S d n) :=
  symmetric_win (glued_symmetric hs hd hc hnS) hF

theorem odd_ge_mem_pair {u n : ℕ} (hu : Odd u) (hn : Odd n) (hle : u≤n) :
    n∈C {2,u} := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hn
  have h : n = 2*(b-a)+u := by omega
  simp only [C,coe_insert,coe_singleton]
  apply (AddSubmonoid.mem_closure_pair 2 u n).mpr
  exact ⟨b-a,1,by simp [h,mul_comm]⟩

/-- Every odd safe move after (16,8u), u odd >=3, leaves a winning
position for the next player. For large odd moves use gluing; for
smaller ones the even generator 8u becomes redundant. -/
theorem scaled_two_generator_odd (u n : ℕ) (hu : 3≤u) (huo : Odd u)
    (hn : 3≤n) (hno : Odd n) :
    Win (insert n ({16,8*u}:Finset ℕ)) := by
  have hc8 : n.Coprime 8 := by
    rw [show (8:ℕ)=2^3 by decide, Nat.coprime_pow_right_iff (by decide : 0<3)]
    exact Nat.coprime_two_right.mpr hno
  by_cases h : u≤n
  · have hs := pair_symmetric (m:=2) (n:=u) (by decide) (by omega)
      (Nat.coprime_two_left.mpr huo)
    have hw := glued_win hs (d:=8) (n:=n) (by decide) hc8
      (odd_ge_mem_pair huo hno h) (by omega)
    simpa [glued,image_insert,image_singleton] using hw
  · have hw := opening16_odd n hn hno
    -- A direct combination is simpler: u = 2a + n.
    obtain ⟨a,ha⟩ := huo
    obtain ⟨b,hb⟩ := hno
    have hre : 8*u=16*(a-b)+8*n := by omega
    have hred : 8*u∈C {16,n} := by
      simp only [C,coe_insert,coe_singleton]
      apply (AddSubmonoid.mem_closure_pair 16 n (8*u)).mpr
      exact ⟨a-b,8,by simpa [nsmul_eq_mul,mul_comm] using hre.symm⟩
    have he : C (insert n ({16,8*u}:Finset ℕ))=C {16,n} := by
      rw [show insert n ({16,8*u}:Finset ℕ) = insert (8*u) ({16,n}:Finset ℕ) by
        ext x; simp [Finset.mem_insert]; tauto]
      exact redundant_insert hred
    exact win_transfer he.symm hw

theorem reply40_odd (n : ℕ) (hn : 3≤n) (hno : Odd n) :
    Win (insert n ({16,40}:Finset ℕ)) := by
  simpa using scaled_two_generator_odd 5 n (by decide) (by decide) hn hno


/-- Strategy stealing for a comparable move. The move t need not be the
greatest gap or an end. It suffices that every safe reply still legal after
t would itself make t redundant. This proves the original position winning
without evaluating a potentially enormous child game. -/
theorem comparable_move_win {S : Finset ℕ} {t : ℕ}
    (ht : Legal S t) (ht1 : t ≠ 1)
    (hc : ∀ u, Legal (insert t S) u → u ≠ 1 → t ∈ C (insert u S)) :
    Win S := by
  rcases total (insert t S) with hw | hl
  · cases hw with
    | intro _ u hu hu1 hul =>
      have hlegalu : Legal S u := ⟨hu.1,fun h => hu.2 (old_subset S t h)⟩
      have he : C (insert u (insert t S)) = C (insert u S) := by
        rw [insert_comm]
        exact redundant_insert (hc u hu hu1)
      exact Win.intro S u hlegalu hu1 (lose_transfer he hul)
  · exact Win.intro S t ht ht1 hl

end QuietEnd
end OMA.S_sylver_coinage_16
