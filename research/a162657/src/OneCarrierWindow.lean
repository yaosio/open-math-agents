import ChargePeriods
import Mathlib.Data.Nat.Prime.Factorial
namespace OneCarrierWindow
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods Finset
open scoped BigOperators
set_option maxHeartbeats 5000000
theorem modlen {q r t L : ℕ} (h : r∣G q t) :
    r∣G q L ↔ r∣G q (L%t) := by
  have hL : L%t+t*(L/t)=L := Nat.mod_add_div _ _
  have hD := period_funding (K:=L/t) h
  have hz : G q L = G q (L%t)+q^(L%t)*G q (t*(L/t)) := by
    calc
      G q L = G q (L%t+t*(L/t)) := congrArg (G q) hL.symm
      _ = _ := Gadd _ _ _
  rw [hz]
  have hMul := dvd_mul_of_dvd_right hD (q^(L%t))
  constructor
  · intro hd
    have hh := Nat.dvd_sub hd hMul
    rw [Nat.add_sub_cancel] at hh
    exact hh
  · exact fun h => dvd_add h hMul

/-- The actual least positive return period, not merely a sufficient gate. -/
theorem exact_gate {s q : ℕ} (hs : s.Prime) (hq : q.Prime) (hne : s≠q) :
    ∃ d≥2, ∀ L : ℕ, q∣G s L ↔ d∣L := by
  have hcp := (Nat.coprime_primes hs hq).mpr hne
  have hEx : ∃ d : ℕ, 0<d ∧ q∣G s d :=
    ⟨q.totient*q, Nat.mul_pos (Nat.totient_pos.mpr hq.pos) hq.pos, geom_return hcp⟩
  let d := Nat.find hEx
  have hd : 0<d ∧ q∣G s d := Nat.find_spec hEx
  have hd2 : 2≤d := by
    by_contra! h
    have he : d=1 := by omega
    rw [he] at hd
    simp [G, hq.ne_one] at hd
  refine ⟨d,hd2,fun L=>?_⟩
  constructor
  · intro h
    have hr : q∣G s (L%d) := (modlen hd.2).mp h
    by_contra hn
    have hr0 : 0<L%d := Nat.pos_of_ne_zero (fun he=>hn (Nat.dvd_of_mod_eq_zero he))
    have hle : d≤L%d := Nat.find_min' hEx ⟨hr0,hr⟩
    have hlt := Nat.mod_lt L hd.1
    omega
  · rintro ⟨k,rfl⟩
    exact period_funding hd.2

noncomputable def gates (P : Finset ℕ) (hP : PrimeSet P) (s q : ℕ) : ℕ :=
  if h : s∈P ∧ q∈P ∧ s≠q then Classical.choose (exact_gate (hP s h.1) (hP q h.2.1) h.2.2) else 1

theorem gate_spec {P : Finset ℕ} (hP : PrimeSet P) {s q : ℕ}
    (hs : s∈P) (hq : q∈P) (hne : s≠q) :
    2≤gates P hP s q ∧ ∀ L : ℕ, q∣G s L ↔ gates P hP s q∣L := by
  simpa only [gates,dif_pos (show s∈P ∧ q∈P ∧ s≠q from ⟨hs,hq,hne⟩)] using
    Classical.choose_spec (exact_gate (hP s hs) (hP q hq) hne)

/-- Factorial-sized window avoiding all cross cancellations. The bound
depends ONLY on the number of target primes, not their sizes or gates.
Small gate primes divide k!, while each larger one strikes at most one
of the k+1 candidate positions. -/
theorem quiet_window {P : Finset ℕ} (hP : PrimeSet P) {s : ℕ} (hs : s∈P) (x : ℕ) :
    ∃ c : ℕ, 0<c ∧ c≤P.card.factorial ∧ QuietAt P s (x+c+1) := by
  classical
  let Q := P.erase s
  let k := Q.card
  let B := k.factorial
  have hB : 0<B := Nat.factorial_pos _
  let L := fun j : ℕ=>1+B*(x/B+1)+B*j
  let ell := fun q : ℕ=>(gates P hP s q).minFac
  have hEll (q : ℕ) (hq : q∈Q) : (ell q).Prime := by
    have hg := (gate_spec hP hs (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm).1
    exact Nat.minFac_prime (by omega)
  let bad := fun q : ℕ=>(range (k+1)).filter (fun j=>ell q∣L j)
  have hBad (q : ℕ) (hq : q∈Q) : (bad q).card≤1 := by
    have hE := hEll q hq
    apply card_le_one.mpr
    intro i hi j hj
    have hiR := mem_range.mp (mem_filter.mp hi).1
    have hjR := mem_range.mp (mem_filter.mp hj).1
    have hiD := (mem_filter.mp hi).2
    have hjD := (mem_filter.mp hj).2
    have hlarge : k<ell q := by
      by_contra! h
      have hD : ell q∣B := hE.dvd_factorial.mpr h
      have h1 : ell q∣B*(x/B+1)+B*i := dvd_add (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_left hD _)
      have hh := Nat.dvd_sub hiD h1
      change ell q∣(1+B*(x/B+1)+B*i)-(B*(x/B+1)+B*i) at hh
      have he : (1+B*(x/B+1)+B*i)-(B*(x/B+1)+B*i)=1 := by omega
      exact hE.not_dvd_one (he ▸ hh)
    have hnot : ¬ell q∣B := fun h=> (not_le_of_gt hlarge) (hE.dvd_factorial.mp h)
    have hlt (u v : ℕ) (hu : u<k+1) (hv : v<k+1)
        (huD : ell q∣L u) (hvD : ell q∣L v) : ¬u<v := by
      intro huv
      have hh := Nat.dvd_sub hvD huD
      have he : L v-L u=B*(v-u) := by
        unfold L
        rw [Nat.add_sub_add_left,Nat.mul_sub_left_distrib]
      rw [he] at hh
      have hdiv := (hE.dvd_mul.mp hh).resolve_left hnot
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hdiv
      omega
    exact le_antisymm (Nat.le_of_not_gt (hlt j i hjR hiR hjD hiD))
      (Nat.le_of_not_gt (hlt i j hiR hjR hiD hjD))
  let Z := Q.biUnion bad
  have hZ : Z.card≤k := by
    calc
      Z.card ≤ ∑ q∈Q,(bad q).card := card_biUnion_le
      _ ≤ ∑ _q∈Q,1 := sum_le_sum hBad
      _ = k := by simp [k]
  have hEx : ∃ j∈range (k+1),j∉Z := by
    by_contra! h
    have hh : (range (k+1)).card≤Z.card := card_le_card h
    simp at hh
    omega
  obtain ⟨j,hj,hjZ⟩ := hEx
  have hjlt := mem_range.mp hj
  let c := B-x%B+B*j
  have hm := Nat.mod_lt x hB
  have hEq : x+c+1=L j := by
    unfold c L
    have hh := Nat.mod_add_div x B
    rw [Nat.mul_succ]
    omega
  have hc0 : 0<c := by unfold c; omega
  have hc : c≤P.card.factorial := by
    have hcard : P.card=k+1 := by
      unfold k Q
      rw [card_erase_of_mem hs]
      have hh : 0<P.card := card_pos.mpr ⟨s,hs⟩
      omega
    rw [hcard,Nat.factorial_succ]
    unfold c
    have hh := Nat.mul_le_mul_left B (show j≤k by omega)
    rw [Nat.succ_mul,mul_comm k B]
    omega
  refine ⟨c,hc0,hc,?_⟩
  apply quiet_of_no_other hP (by omega)
  intro q hq hqs hDiv
  have hqQ : q∈Q := mem_erase.mpr ⟨hqs,hq⟩
  have hGate := ((gate_spec hP hs hq hqs.symm).2 _).mp hDiv
  have hD : ell q∣L j := hEq ▸ (Nat.minFac_dvd _).trans hGate
  exact hjZ (mem_biUnion.mpr ⟨q,hqQ,mem_filter.mpr ⟨hj,hD⟩⟩)


#print axioms exact_gate
#print axioms quiet_window
end OneCarrierWindow
