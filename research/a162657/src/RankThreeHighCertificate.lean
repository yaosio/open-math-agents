import RankThreeSaturationHigh
namespace RankThreeHighCertificate
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open RankThreeSaturationHigh
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def candidate (A B:ℕ):ℕ:=((A-1)*(B-1)+(A+B-1)-1)/(A+B-1)

theorem candidate_eq {A B s c:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B)
    (hc:0<c) (h:Core A B s c):candidate A B=s:=by
  obtain ⟨h1,h2⟩:=core_small hs hA hB hc h
  let D:=A+B-1
  let K:=(A-1)*(B-1)
  have hD:0<D:=by unfold D;omega
  have hs0:0<s:=hs.pos
  change D*(s-1)<K at h1
  change K≤D*s at h2
  change (K+D-1)/D=s
  apply Nat.div_eq_of_lt_le
  · have he:D*s=D*(s-1)+D:=by rw [←Nat.mul_succ];congr 1;omega
    rw [mul_comm,he]
    omega
  · have he:(s+1)*D=s*D+D:=by ring
    rw [he,mul_comm s D]
    omega

/-- Finite search predicate uses the uniquely determined candidate s,
so there is no additional prime-base search dimension. -/
def highBad (a r b c:ℕ):Prop:=
  let A:=2^(a+1)
  let B:=r^(b+1)
  let s:=candidate A B
  0<a ∧ 3≤r ∧ r%2=1 ∧ 0<b ∧ 4≤c ∧ A≤65536 ∧ B≤65536 ∧ r<s ∧ s≤64 ∧
    s^c≤A*B ∧ Core A B s c

instance (a r b c:ℕ):Decidable (highBad a r b c):=by unfold highBad Core;infer_instance

-- Split by the binary exponent to keep the kernel reductions small.
theorem check_0 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 0 r.val b.val c.val := by decide
theorem check_1 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 1 r.val b.val c.val := by decide
theorem check_2 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 2 r.val b.val c.val := by decide
theorem check_3 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 3 r.val b.val c.val := by decide
theorem check_4 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 4 r.val b.val c.val := by decide
theorem check_5 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 5 r.val b.val c.val := by decide
theorem check_6 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 6 r.val b.val c.val := by decide
theorem check_7 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 7 r.val b.val c.val := by decide
theorem check_8 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 8 r.val b.val c.val := by decide
theorem check_9 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 9 r.val b.val c.val := by decide
theorem check_10 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 10 r.val b.val c.val := by decide
theorem check_11 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 11 r.val b.val c.val := by decide
theorem check_12 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 12 r.val b.val c.val := by decide
theorem check_13 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 13 r.val b.val c.val := by decide
theorem check_14 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 14 r.val b.val c.val := by decide
theorem check_15 : ∀ r:Fin 64,∀ b:Fin 10,∀ c:Fin 14,¬highBad 15 r.val b.val c.val := by decide
theorem finite_high (a:Fin 16) (r:Fin 64) (b:Fin 10) (c:Fin 14):¬highBad a.val r.val b.val c.val:=by
  have ha:a.val<16:=a.isLt
  interval_cases ha':a.val
  · exact check_0 r b c
  · exact check_1 r b c
  · exact check_2 r b c
  · exact check_3 r b c
  · exact check_4 r b c
  · exact check_5 r b c
  · exact check_6 r b c
  · exact check_7 r b c
  · exact check_8 r b c
  · exact check_9 r b c
  · exact check_10 r b c
  · exact check_11 r b c
  · exact check_12 r b c
  · exact check_13 r b c
  · exact check_14 r b c
  · exact check_15 r b c
theorem no_high {r s a b c:ℕ} (hr:r.Prime) (hs:s.Prime) (hr2:r≠2) (hs2:s≠2)
    (hrs:r<s) (ha:0<a) (hb:0<b) (hc:4≤c):
    ¬Core (2^(a+1)) (r^(b+1)) s c:=by
  intro h
  have hA:4≤(2:ℕ)^(a+1):=by simpa using Nat.pow_le_pow_right (by decide :0<(2:ℕ)) (show 2≤a+1 by omega)
  have hB:4≤r^(b+1):=(Nat.pow_le_pow_left hr.two_le 2).trans (Nat.pow_le_pow_right hr.pos (by omega))
  have hO:Odd (r^(b+1)) := (hr.odd_of_ne_two hr2).pow
  obtain ⟨hAcap,hBcap,hsCap⟩:=high_exponent_bound hs hs2 hA hB hO hc h
  have haCap:a<16:=by
    by_contra! hn
    have hh:=Nat.pow_le_pow_right (by decide :0<(2:ℕ)) (by omega :17≤a+1)
    norm_num at hh
    omega
  have hr3:3≤r:=by have :=hr.two_le;omega
  have hbCap:b<10:=by
    by_contra! hn
    have hh:3^11≤r^(b+1):=(Nat.pow_le_pow_left hr3 11).trans (Nat.pow_le_pow_right hr.pos (by omega))
    norm_num at hh
    omega
  have hrCap:r<64:=by omega
  have hs5:5≤s:=by have hh:=hs.eq_two_or_odd.resolve_left hs2;omega
  have hPow:s^c≤2^(a+1)*r^(b+1):=by
    have hG:s^c≤G s (c+1):=by rw [Gsucc];omega
    exact hG.trans (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hr.pos _)) (core_dvd hs h))
  have hcCap:c<14:=by
    by_contra! hn
    have hh:5^14≤s^c:=(Nat.pow_le_pow_left hs5 14).trans (Nat.pow_le_pow_right hs.pos hn)
    have hu:=Nat.mul_le_mul hAcap hBcap
    norm_num at hh hu
    omega
  have hS:=candidate_eq hs hA hB (by omega) h
  have hBad:highBad a r b c:=by
    unfold highBad;dsimp only
    rw [hS]
    exact ⟨ha,hr3,hr.eq_two_or_odd.resolve_left hr2,hb,hc,hAcap,hBcap,hrs,hsCap,hPow,h⟩
  exact finite_high ⟨a,haCap⟩ ⟨r,hrCap⟩ ⟨b,hbCap⟩ ⟨c,hcCap⟩ hBad

#print axioms finite_high
#print axioms no_high
end RankThreeHighCertificate
