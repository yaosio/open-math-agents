import Mathlib.Tactic
namespace CyclicThree

def groupLen (e v : ℕ) := 2*3^(e-v-1)
def residue (e v i : ℕ) := 3^v*(2^i % 3^(e-v))

lemma residue_lt {e v i : ℕ} (hv : v≤e) : residue e v i < 3^e := by
  unfold residue
  have hp : 3^v * 3^(e-v) = (3:ℕ)^e := by rw [←pow_add,Nat.add_sub_of_le hv]
  rw [←hp]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)

lemma pow_period {c L x : ℕ} (hc : 1<c) (h : 2^L % c = 1) :
    2^x % c = 2^(x%L) % c := by
  have hsplit : x%L + L*(x/L) = x := Nat.mod_add_div _ _
  calc
    2^x % c = (2^(x%L) * (2^L)^(x/L))%c := by
      rw [←pow_mul,←pow_add,hsplit]
    _ = ((2^(x%L)%c) * ((2^L)^(x/L)%c))%c := Nat.mul_mod _ _ _
    _ = 2^(x%L)%c := by rw [Nat.pow_mod (2^L) (x/L) c,h,one_pow,Nat.mod_eq_of_lt hc,mul_one,Nat.mod_mod]

lemma residue_mul_zero {e v u i j : ℕ} (h : e ≤ v+u) : residue e v i * residue e u j % 3^e = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have hd : (3:ℕ)^e ∣ 3^(v+u) := pow_dvd_pow 3 h
  unfold residue
  have he : (3:ℕ)^v*(2^i%3^(e-v)) * (3^u*(2^j%3^(e-u))) =
    3^(v+u)*((2^i%3^(e-v))*(2^j%3^(e-u))) := by rw [pow_add]; ring
  rw [he]
  exact dvd_mul_of_dvd_left hd _

/-- Nonzero residue product is a cyclic sum of discrete exponents after projection to the product's valuation group. -/
theorem residue_mul {e v u i j : ℕ} (h : v+u<e)
    (hperiod : 2^(groupLen e (v+u)) % 3^(e-(v+u)) = 1) :
    residue e v i * residue e u j % 3^e =
      residue e (v+u) ((i+j)%groupLen e (v+u)) := by
  let t := v+u
  let c := 3^(e-t)
  have ht : t<e := h
  have hc : 1<c := by
    dsimp [c]; have hx : 0<e-t := by omega
    exact one_lt_pow₀ (by decide : 1 < (3:ℕ)) (by omega)
  have hp : 3^t*c = (3:ℕ)^e := by dsimp [c]; rw [←pow_add,Nat.add_sub_of_le (by omega)]
  have hdv : c ∣ 3^(e-v) := pow_dvd_pow 3 (by dsimp [t]; omega)
  have hdu : c ∣ 3^(e-u) := pow_dvd_pow 3 (by dsimp [t]; omega)
  have he : residue e v i * residue e u j =
      3^t*((2^i%3^(e-v))*(2^j%3^(e-u))) := by dsimp [residue,t]; rw [pow_add]; ring
  have hm : ((2^i%3^(e-v))*(2^j%3^(e-u)))%c = 2^(i+j)%c := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdv, Nat.mod_mod_of_dvd _ hdu,
      ←Nat.mul_mod,←pow_add]
  rw [he,←hp,Nat.mul_mod_mul_left,hm,pow_period hc hperiod]
  rfl

#print axioms residue_mul
#print axioms residue_mul_zero
end CyclicThree
