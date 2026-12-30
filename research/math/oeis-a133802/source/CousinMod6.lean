import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace CousinMod6

-- Exact predicate in the LTS statement, kept self-contained.
def Cousin (p : ℕ) : Prop := p.Prime ∧ ((p+4).Prime ∨ (4<p ∧ (p-4).Prime))
def Start (p : ℕ) : Prop := p%6=1 ∧ p.Prime ∧ (p+4).Prime

theorem prime_mod6 {p : ℕ} (hp : p.Prime) (h : 3<p) :
    p%6=1 ∨ p%6=5 := by
  have h2 : p%2=1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have h3 : p%3≠0 := by
    intro hz
    have hd : 3∣p := Nat.dvd_of_mod_eq_zero hz
    have he := (hp.dvd_iff_eq (by decide : (3:ℕ)≠1)).mp hd
    omega
  omega

theorem large_start {p : ℕ} (hp : p.Prime) (hq : (p+4).Prime) (h : 3<p) :
    Start p := by
  have hp' := prime_mod6 hp h
  have hq' := prime_mod6 hq (by omega)
  exact ⟨by omega,hp,hq⟩

theorem start_cousin {a : ℕ} (h : Start a) : Cousin a :=
  ⟨h.2.1,Or.inl h.2.2⟩

theorem end_cousin {a : ℕ} (h : Start a) : Cousin (a+4) := by
  refine ⟨h.2.2,Or.inr ⟨by have hp:=h.2.1.two_le;omega,?_⟩⟩
  simpa using h.2.1

theorem classify {p : ℕ} (h : Cousin p) :
    p=3 ∨ Start p ∨ ∃ a, Start a ∧ p=a+4 := by
  have hp := h.1
  have ht := hp.two_le
  by_cases h2 : p=2
  · subst p
    norm_num [Cousin] at h
    exact False.elim ((by decide : ¬ Nat.Prime 6) h.2)
  by_cases h3 : p=3
  · exact Or.inl h3
  have hbig : 3<p := by omega
  rcases h.2 with hf|⟨hb,hf⟩
  · exact Or.inr (Or.inl (large_start hp hf hbig))
  · have hsmall := hf.two_le
    by_cases he : p=7
    · subst p
      exact Or.inr (Or.inl (by unfold Start; exact ⟨by decide,by decide,by decide⟩ : Start 7))
    have hgt : 3<p-4 := by
      have hm := prime_mod6 hp hbig
      omega
    have hback : (p-4+4).Prime := by rwa [Nat.sub_add_cancel (by omega : 4≤p)]
    exact Or.inr (Or.inr ⟨p-4,large_start hf hback hgt,by omega⟩)

theorem start_res {p : ℕ} (h : Start p) : p%6=1 := h.1

/-- All positive multiples of six above six reduce to two regular starts. -/
theorem multiple_six_iff {n : ℕ} (hn : n%6=0) (hbig : 6<n) :
    (∃ p q, Cousin p ∧ Cousin q ∧ n=p+q) ↔
      ∃ a b, Start a ∧ Start b ∧ n=a+b+4 := by
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    rcases classify hp with h3|hps|⟨a,ha,hpa⟩ <;>
      rcases classify hq with h3'|hqs|⟨b,hb,hqb⟩
    · omega
    · have x:=hqs.1; omega
    · have x:=hb.1; omega
    · have x:=hps.1; omega
    · have x:=hps.1; have y:=hqs.1; omega
    · exact ⟨p,b,hps,hb,by omega⟩
    · have x:=ha.1; omega
    · exact ⟨a,q,ha,hqs,by omega⟩
    · have x:=ha.1; have y:=hb.1; omega
  · rintro ⟨a,b,ha,hb,he⟩
    exact ⟨a,b+4,start_cousin ha,end_cousin hb,by omega⟩

/-- A represented multiple of six immediately certifies its two ±4 neighbors. -/
theorem adjacent_from_middle {n : ℕ} (hn : n%6=0) (hbig : 6<n)
    (h : ∃ p q, Cousin p ∧ Cousin q ∧ n=p+q) :
    (∃ p q, Cousin p ∧ Cousin q ∧ n-4=p+q) ∧
    (∃ p q, Cousin p ∧ Cousin q ∧ n+4=p+q) := by
  obtain ⟨a,b,ha,hb,he⟩ := (multiple_six_iff hn hbig).mp h
  exact ⟨⟨a,b,start_cousin ha,start_cousin hb,by omega⟩,
         ⟨a+4,b+4,end_cousin ha,end_cousin hb,by omega⟩⟩

/-- Exact reduction of LTS H2, threshold 10000, to one residue class. -/
theorem tail_iff :
    (∀ n : ℕ, 10000<n → Even n → ∃ p q, Cousin p ∧ Cousin q ∧ n=p+q) ↔
    (∀ n : ℕ, 10000<n → n%6=0 → ∃ a b, Start a ∧ Start b ∧ n=a+b+4) := by
  constructor
  · intro h n hn hm
    apply (multiple_six_iff hm (by omega)).mp
    exact h n hn ⟨n/2,by omega⟩
  · intro h n hn he
    obtain ⟨k,hk⟩ := he
    have hm : n%6=0 ∨ n%6=2 ∨ n%6=4 := by omega
    rcases hm with h0|h2|h4
    · exact (multiple_six_iff h0 (by omega)).mpr (h n hn h0)
    · have hm' : (n+4)%6=0 := by omega
      have hu := (multiple_six_iff hm' (by omega)).mpr (h (n+4) (by omega) hm')
      obtain ⟨p,q,hp,hq,hE⟩ := (adjacent_from_middle hm' (by omega) hu).1
      exact ⟨p,q,hp,hq,by omega⟩
    · have hm' : (n-4)%6=0 := by omega
      have hu := (multiple_six_iff hm' (by omega)).mpr (h (n-4) (by omega) hm')
      obtain ⟨p,q,hp,hq,hE⟩ := (adjacent_from_middle hm' (by omega) hu).2
      exact ⟨p,q,hp,hq,by omega⟩

end CousinMod6
#print axioms CousinMod6.tail_iff
