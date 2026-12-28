import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic
namespace FastPrime

def fp {p : ℕ} (a : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | f+1, e =>
    let r := fp a f (e/2)
    if e % 2 = 0 then r*r else r*r*a

theorem fp_correct {p : ℕ} (a : ZMod p) (f e : ℕ) (he : e < 2^f) : fp a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have h : e = 0 := by simp at he; omega
    subst e
    simp [fp]
  | succ f ih =>
    rw [pow_succ] at he
    have hd : e/2 < 2^f := by omega
    rw [fp, ih (e/2) hd]
    by_cases h : e % 2 = 0
    · rw [if_pos h, ← pow_add]
      congr 1
      omega
    · rw [if_neg h, ← pow_add, ← pow_succ]
      congr 1
      omega

/-- Kernel-verifiable Lucas certificate using structural binary powering. -/
theorem lucas_fast (p a f : ℕ) (ps : List ℕ)
    (hsize : p-1 < 2^f) (hprod : ps.prod = p-1)
    (hprime : ∀ q ∈ ps, Nat.Prime q)
    (hpow : fp (a : ZMod p) f (p-1) = 1)
    (hnot : ps.all (fun q => decide (fp (a : ZMod p) f ((p-1)/q) ≠ 1)) = true) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · exact (fp_correct _ _ _ hsize).symm.trans hpow
  · intro q hq hqd
    have hm : q ∈ ps := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod.symm ▸ hqd)
    have hn := List.all_eq_true.mp hnot q hm
    have hsub : (p-1)/q < 2^f := (Nat.div_le_self _ _).trans_lt hsize
    rwa [decide_eq_true_eq, fp_correct _ _ _ hsub] at hn
#print axioms lucas_fast
end FastPrime
namespace FastPrime
structure PCert where
  p : ℕ
  a : ℕ
  f : ℕ
  ps : List ℕ

def checkP (known : List ℕ) (r : PCert) : Bool :=
  decide (r.p-1 < 2^r.f) && (r.ps.prod == r.p-1) &&
  r.ps.all (fun q => known.contains q) &&
  decide (fp (r.a : ZMod r.p) r.f (r.p-1) = 1) &&
  r.ps.all (fun q => decide (fp (r.a : ZMod r.p) r.f ((r.p-1)/q) ≠ 1))

def checkPs : List ℕ → List PCert → Bool
  | _, [] => true
  | known, r :: rs => checkP known r && checkPs (r.p::known) rs

lemma checkP_sound {known : List ℕ} (hp : ∀ q ∈ known, Nat.Prime q) {r : PCert}
    (hc : checkP known r = true) : Nat.Prime r.p := by
  simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hs,hprod⟩,hknown⟩,hpow⟩,hnot⟩ := hc
  exact lucas_fast r.p r.a r.f r.ps hs hprod
    (fun q hq => hp q (List.contains_iff_mem.mp (List.all_eq_true.mp hknown q hq))) hpow hnot

lemma checkPs_sound {known : List ℕ} {rs : List PCert}
    (hp : ∀ q ∈ known, Nat.Prime q) (hc : checkPs known rs = true) :
    ∀ q ∈ rs.map PCert.p, Nat.Prime q := by
  induction rs generalizing known with
  | nil => simp
  | cons r rs ih =>
    rw [checkPs, Bool.and_eq_true] at hc
    have hr := checkP_sound hp hc.1
    intro q hq
    rw [List.map_cons, List.mem_cons] at hq
    rcases hq with hq|hq
    · simpa [hq] using hr
    · apply ih (known:=r.p::known) _ hc.2 q hq
      intro s hs
      rcases List.mem_cons.mp hs with hs|hs
      · simpa [hs] using hr
      · exact hp s hs
#print axioms checkPs_sound
end FastPrime
