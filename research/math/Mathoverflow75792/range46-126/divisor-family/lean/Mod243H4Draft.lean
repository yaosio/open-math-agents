import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic
namespace PackedBounds

/-- One guard bit per fixed-width natural digit. -/
def pack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^(w+1) * pack w xs + x

def guards (w n : ℕ) : ℕ := pack w (List.replicate n (2^w))

def checkLe (w : ℕ) (xs ys : List ℕ) : Bool :=
  let g := guards w xs.length
  ((g + pack w ys - pack w xs) &&& g) == g

lemma guards_succ (w n : ℕ) : guards w (n+1) = 2^(w+1)*guards w n + 2^w := by
  simp [guards, List.replicate_succ, pack]

lemma pack_le_guards (w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2^w) : pack w xs ≤ guards w xs.length := by
  induction xs with
  | nil => simp [pack,guards]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, guards_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.le_of_lt hx)

/-- AND separates cleanly at a power-of-two digit boundary. -/
lemma and_concat {i a b x y : ℕ} (ha : a < 2^i) (hb : b < 2^i) :
    (2^i*x+a) &&& (2^i*y+b) = 2^i*(x &&& y)+(a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left ha)]
  by_cases h : j < i <;> simp [h, Nat.testBit_and]

/-- A single bitwise natural-number test certifies every component inequality. -/
theorem checkLe_sound (w : ℕ) (xs ys : List ℕ) (hlen : xs.length=ys.length)
    (hx : ∀ x ∈ xs, x < 2^w) (hy : ∀ y ∈ ys, y < 2^w)
    (hc : checkLe w xs ys = true) : List.Forall₂ (· ≤ ·) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Forall₂.nil
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length=ys.length := by simpa using hlen
      have xlt := hx x (by simp)
      have ylt := hy y (by simp)
      have xt : ∀ z ∈ xs, z < 2^w := fun z hz => hx z (by simp [hz])
      have yt : ∀ z ∈ ys, z < 2^w := fun z hz => hy z (by simp [hz])
      let B := 2^w
      let C := 2^(w+1)
      let G := guards w xs.length
      let X := pack w xs
      let Y := pack w ys
      have hB : 0 < B := by dsimp [B]; positivity
      have hC : C = 2*B := by dsimp [B,C]; rw [pow_succ]; ring
      have hX : X ≤ G := pack_le_guards w xs xt
      have hxle : x ≤ B+y := by dsimp [B]; omega
      have htail : X ≤ G+Y := by omega
      have h₁ := Nat.sub_add_cancel hxle
      have h₂ := Nat.sub_add_cancel htail
      have h₃ := congrArg (fun z => C*z) h₂
      simp only [Nat.mul_add] at h₃
      have hZ : guards w (x::xs).length + pack w (y::ys) - pack w (x::xs) =
          C*(G+Y-X)+(B+y-x) := by
        apply Nat.sub_eq_of_eq_add
        rw [List.length_cons, guards_succ, pack, pack]
        change C*G+B + (C*Y+y) = C*(G+Y-X)+(B+y-x)+(C*X+x)
        have h₄ : C*(G+Y) = C*G+C*Y := Nat.mul_add _ _ _
        omega
      have hD : B+y-x < C := by change y < B at ylt; omega
      have hBC : B<C := by omega
      have h' : (C*(G+Y-X)+(B+y-x)) &&& (C*G+B) = C*G+B := by
        unfold checkLe at hc
        simp only [beq_iff_eq] at hc
        rw [hZ, List.length_cons, guards_succ] at hc
        exact hc
      have hstep := and_concat (i:=w+1) (x:=G+Y-X) (y:=G) hD hBC
      change (C*(G+Y-X)+(B+y-x)) &&& (C*G+B) = C*((G+Y-X)&&&G)+((B+y-x)&&&B) at hstep
      rw [hstep] at h'
      have hlow : (B+y-x)&&&B = B := by
        have hmod := congrArg (fun z => z%C) h'
        simp only [Nat.mul_add_mod_self_left] at hmod
        rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hD),Nat.mod_eq_of_lt hBC] at hmod
      have htest := congrArg (fun z => z.testBit w) hlow
      have hbit : B.testBit w = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by rfl) hBC
      rw [Nat.testBit_and,hbit,Bool.and_true] at htest
      have hdge : B ≤ B+y-x := Nat.ge_two_pow_of_testBit htest
      have hxy : x ≤ y := by omega
      have hhigh : (G+Y-X)&&&G = G := by
        rw [hlow] at h'
        have hm : C*((G+Y-X)&&&G) = C*G := Nat.add_right_cancel h'
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0<C) hm
      have htailCheck : checkLe w xs ys = true := by
        unfold checkLe
        simp only [beq_iff_eq]
        exact hhigh
      exact List.Forall₂.cons hxy (ih ys hlen' xt yt htailCheck)

lemma pack_mul (w a : ℕ) (xs : List ℕ) : pack w (xs.map (fun x => a*x)) = a*pack w xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack,ih]; ring

lemma pack_add_const (w a : ℕ) (xs : List ℕ) :
    pack w (xs.map (fun x => x+a)) = pack w xs + a*pack w (List.replicate xs.length 1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack,ih,List.replicate_succ]; ring

lemma pack_append (w : ℕ) (xs ys : List ℕ) :
    pack w (xs++ys) = 2^((w+1)*xs.length)*pack w ys + pack w xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append,pack,ih,List.length_cons,Nat.mul_succ,pow_add,pack]
    ring

lemma pack_lt (w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2^(w+1)) :
    pack w xs < 2^((w+1)*xs.length) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [pack,List.length_cons]
    calc
      2^(w+1)*pack w xs+x < 2^(w+1)*(pack w xs+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ 2^(w+1)*2^((w+1)*xs.length) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [Nat.mul_succ,pow_add _ ((w+1)*xs.length) (w+1)]; ring

/-- Rotate the packed representation by a whole number of digits, without unpacking it. -/
theorem pack_rotate (w : ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ xs.length)
    (h : ∀ x ∈ xs, x < 2^(w+1)) :
    pack w (xs.drop r ++ xs.take r) = pack w xs / 2^((w+1)*r) +
      (pack w xs % 2^((w+1)*r)) * 2^((w+1)*(xs.length-r)) := by
  have ht : (xs.take r).length = r := by simp [List.length_take, min_eq_left hr]
  have hp := pack_append w (xs.take r) (xs.drop r)
  rw [List.take_append_drop,ht] at hp
  have hlo : pack w (xs.take r) < 2^((w+1)*r) := by
    have H := pack_lt w (xs.take r) (fun x hx => h x (List.mem_of_mem_take hx))
    simpa only [ht] using H
  rw [hp, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlo,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hlo,pack_append,List.length_drop]
  ring

def addPos (a x : ℕ) : ℕ := if x=0 then 0 else x+a
def mask (x : ℕ) : ℕ := if x=0 then 0 else 1
lemma pack_add_pos (w a : ℕ) (xs : List ℕ) :
    pack w (xs.map (addPos a)) = pack w xs + a*pack w (xs.map mask) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    by_cases h : x=0 <;> simp [pack,ih,addPos,mask,h] <;> ring

lemma forall₂_get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (i : ℕ) (hx : i<xs.length) (hy : i<ys.length) : R xs[i] ys[i] := by
  induction h generalizing i with
  | nil => simp at hx
  | @cons x y xs ys hxy hrest ih =>
    cases i with
    | zero => simpa using hxy
    | succ i => exact ih i (by simpa using hx) (by simpa using hy)

lemma rotated_get (xs : List ℕ) (r s : ℕ) (hr : r<xs.length) (hs : s<xs.length) :
    (xs.drop r ++ xs.take r)[s]'(by simp [List.length_drop,List.length_take,min_eq_left (Nat.le_of_lt hr)]; omega)
    = xs[(r+s)%xs.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h : r+s < xs.length
  · rw [List.getElem_append_left (by simp [List.length_drop]; omega),List.getElem_drop]
    congr 1
    exact (Nat.mod_eq_of_lt h).symm
  · rw [List.getElem_append_right (by simp [List.length_drop]; omega),List.getElem_take]
    congr 1
    rw [List.length_drop,Nat.mod_eq_sub_mod (by omega : xs.length ≤ r+s),Nat.mod_eq_of_lt (by omega : r+s-xs.length < xs.length)]
    omega

def rotPacked (w n p r : ℕ) : ℕ :=
  let q := 2^((w+1)*r)
  p/q + (p%q)*2^((w+1)*(n-r))

def rowMax (xs : List ℕ) := xs.max?.getD 0
def rowMin (xs : List ℕ) := xs.min?.getD 0

lemma le_rowMax {xs : List ℕ} {x : ℕ} (hx : x∈xs) : x ≤ rowMax xs :=
  List.le_max?_getD_of_mem hx
lemma rowMin_le {xs : List ℕ} {x : ℕ} (hx : x∈xs) : rowMin xs ≤ x :=
  List.min?_getD_le_of_mem hx

/-- Check one whole row of cyclic product inequalities by one packed comparison. -/
def mulOne (w a r : ℕ) (xs ys : List ℕ) : Bool :=
  if a*rowMax xs ≤ rowMin ys then true else
    let g := guards w xs.length
    ((g + rotPacked w ys.length (pack w ys) r - a*pack w xs) &&& g) == g

theorem mulOne_sound {w a r : ℕ} {xs ys : List ℕ} (hlen : xs.length=ys.length)
    (hr : r<ys.length) (hx : a*rowMax xs < 2^w) (hy : rowMax ys < 2^w)
    (hc : mulOne w a r xs ys = true) {s : ℕ} (hs : s<xs.length) :
    a*xs[s] ≤ ys[(r+s)%ys.length]'(Nat.mod_lt _ (by omega)) := by
  unfold mulOne at hc
  split at hc
  · rename_i h
    exact (Nat.mul_le_mul_left _ (le_rowMax (List.getElem_mem hs))).trans
      (h.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ (by omega)))))
  · have hx' : ∀ z ∈ xs.map (fun x => a*x), z < 2^w := by
      intro z hz
      obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hz
      exact (Nat.mul_le_mul_left _ (le_rowMax hm)).trans_lt hx
    have hy' : ∀ z ∈ ys.drop r ++ ys.take r, z < 2^w := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact (le_rowMax (List.mem_of_mem_drop h)).trans_lt hy
      · exact (le_rowMax (List.mem_of_mem_take h)).trans_lt hy
    have hp := pack_rotate w ys r (Nat.le_of_lt hr) (fun z hz =>
      (le_rowMax hz).trans_lt (hy.trans (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : w < w+1))))
    have ch : checkLe w (xs.map (fun x => a*x)) (ys.drop r ++ ys.take r) = true := by
      unfold checkLe
      rw [List.length_map,pack_mul,hp]
      exact hc
    have hl : (xs.map (fun x => a*x)).length = (ys.drop r ++ ys.take r).length := by
      simp [List.length_drop,List.length_take,min_eq_left (Nat.le_of_lt hr)]; omega
    have h := forall₂_get (checkLe_sound w _ _ hl hx' hy' ch) s (by simpa using hs) (by rw [←hl]; simpa using hs)
    rw [List.getElem_map,rotated_get ys r s hr (by omega)] at h
    exact h

/-- Like mulOne, skipping zero entries that represent unreachable residues. -/
def addOne (w a r : ℕ) (xs ys : List ℕ) : Bool :=
  if a+rowMax xs ≤ rowMin ys then true else
    let g := guards w xs.length
    ((g + rotPacked w ys.length (pack w ys) r - (pack w xs+a*pack w (xs.map mask))) &&& g) == g

theorem addOne_sound {w a r : ℕ} {xs ys : List ℕ} (hlen : xs.length=ys.length)
    (hr : r<ys.length) (hx : a+rowMax xs < 2^w) (hy : rowMax ys < 2^w)
    (hc : addOne w a r xs ys = true) {s : ℕ} (hs : s<xs.length) (hpos : 0<xs[s]) :
    a+xs[s] ≤ ys[(r+s)%ys.length]'(Nat.mod_lt _ (by omega)) := by
  unfold addOne at hc
  split at hc
  · rename_i h
    exact (Nat.add_le_add_left (le_rowMax (List.getElem_mem hs)) _).trans
      (h.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ (by omega)))))
  · have hx' : ∀ z ∈ xs.map (addPos a), z < 2^w := by
      intro z hz
      obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hz
      unfold addPos
      split
      · positivity
      · have h := Nat.add_le_add_left (le_rowMax hm) a
        omega
    have hy' : ∀ z ∈ ys.drop r ++ ys.take r, z < 2^w := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact (le_rowMax (List.mem_of_mem_drop h)).trans_lt hy
      · exact (le_rowMax (List.mem_of_mem_take h)).trans_lt hy
    have hp := pack_rotate w ys r (Nat.le_of_lt hr) (fun z hz =>
      (le_rowMax hz).trans_lt (hy.trans (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : w < w+1))))
    have ch : checkLe w (xs.map (addPos a)) (ys.drop r ++ ys.take r) = true := by
      unfold checkLe
      rw [List.length_map,pack_add_pos,hp]
      exact hc
    have hl : (xs.map (addPos a)).length = (ys.drop r ++ ys.take r).length := by
      simp [List.length_drop,List.length_take,min_eq_left (Nat.le_of_lt hr)]; omega
    have h := forall₂_get (checkLe_sound w _ _ hl hx' hy' ch) s (by simpa using hs) (by rw [←hl]; simpa using hs)
    rw [List.getElem_map,rotated_get ys r s hr (by omega)] at h
    simp only [addPos,if_neg (by omega : ¬ xs[s]=0)] at h
    omega

def mulCheck (w : ℕ) (A B C : List ℕ) : Bool :=
  decide (A.length=C.length) && decide (B.length=C.length) &&
  decide (rowMax A*rowMax B<2^w) && decide (rowMax C<2^w) &&
  (if rowMax A*rowMax B≤rowMin C then true else
    (List.range C.length).all fun r => mulOne w (A[r]?.getD 0) r B C)

theorem mulCheck_sound {w : ℕ} {A B C : List ℕ} (hc : mulCheck w A B C = true)
    {r s : ℕ} (hr : r<A.length) (hs : s<B.length) (hC : 0<C.length) :
    A[r]*B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) := by
  simp only [mulCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hy⟩,h⟩ := hc
  split at h
  · rename_i hmax
    exact (Nat.mul_le_mul (le_rowMax (List.getElem_mem hr)) (le_rowMax (List.getElem_mem hs))).trans
      (hmax.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ hC))))
  · have hrow := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
    rw [List.getElem?_eq_getElem hr] at hrow
    simp only [Option.getD_some] at hrow
    exact mulOne_sound hb (by omega) ((Nat.mul_le_mul_right _ (le_rowMax (List.getElem_mem hr))).trans_lt hp) hy hrow hs

def addCheck (w : ℕ) (A B C : List ℕ) : Bool :=
  decide (A.length=C.length) && decide (B.length=C.length) &&
  decide (rowMax A+rowMax B<2^w) && decide (rowMax C<2^w) &&
  (if rowMax A+rowMax B≤rowMin C then true else
    (List.range C.length).all fun r =>
      let a:=A[r]?.getD 0
      if a=0 then true else addOne w a r B C)

theorem addCheck_sound {w : ℕ} {A B C : List ℕ} (hc : addCheck w A B C = true)
    {r s : ℕ} (hr : r<A.length) (hs : s<B.length) (hC : 0<C.length)
    (hrp : 0<A[r]) (hsp : 0<B[s]) : A[r]+B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) := by
  simp only [addCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hy⟩,h⟩ := hc
  split at h
  · rename_i hmax
    exact (Nat.add_le_add (le_rowMax (List.getElem_mem hr)) (le_rowMax (List.getElem_mem hs))).trans
      (hmax.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ hC))))
  · have hrow := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
    rw [List.getElem?_eq_getElem hr] at hrow
    simp only [Option.getD_some,if_neg (by omega : ¬ A[r]=0)] at hrow
    exact addOne_sound hb (by omega) ((Nat.add_le_add_right (le_rowMax (List.getElem_mem hr)) _).trans_lt hp) hy hrow hs hsp

end PackedBounds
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

end CyclicThree
namespace GroupedMod
open PackedBounds CyclicThree

def project (L : ℕ) (xs : List ℕ) : List ℕ :=
  if L=xs.length then xs else
    (List.range L).map fun r => rowMax ((List.range (xs.length/L+1)).map fun q => xs[r+L*q]?.getD 0)

lemma project_length (L : ℕ) (xs : List ℕ) : (project L xs).length=L := by
  unfold project
  split <;> simp_all

lemma project_bound {L : ℕ} {xs : List ℕ} (hL : 0<L) {i : ℕ} (hi : i<xs.length) :
    xs[i] ≤ (project L xs)[i%L]'(by rw [project_length]; exact Nat.mod_lt _ hL) := by
  unfold project
  split
  · rename_i h
    have he : i%L=i := Nat.mod_eq_of_lt (by omega)
    -- dependent array index equality
    have hh : xs[i%L]'(by omega) = xs[i] := by congr 1
    rw [hh]
  · rw [List.getElem_map,List.getElem_range]
    apply le_rowMax
    apply List.mem_map.mpr
    refine ⟨i/L,List.mem_range.mpr (by have h := Nat.div_le_div_right (Nat.le_of_lt hi) (c:=L); omega),?_⟩
    have he : i%L+L*(i/L)=i := Nat.mod_add_div _ _
    rw [he,List.getElem?_eq_getElem hi]
    rfl

def groupValues (e v : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range (groupLen e v)).map fun j => xs[residue e v j]?.getD 0

lemma groupValues_length (e v : ℕ) (xs : List ℕ) : (groupValues e v xs).length=groupLen e v := by simp [groupValues]

lemma groupValues_get {e v j : ℕ} {xs : List ℕ} (hxs : xs.length=3^e) (hv : v<e) (hj : j<groupLen e v) :
    (groupValues e v xs)[j]'(by rwa [groupValues_length]) = xs[residue e v j]'(by rw [hxs]; exact residue_lt (Nat.le_of_lt hv)) := by
  simp only [groupValues,List.getElem_map,List.getElem_range]
  rw [List.getElem?_eq_getElem (by rw [hxs]; exact residue_lt (Nat.le_of_lt hv))]
  rfl

/-- A whole valuation block can often be certified by one max/min comparison, before constructing any projections. -/
def projectedMulCheck (w : ℕ) (a b c : List ℕ) : Bool :=
  if rowMax a*rowMax b≤rowMin c then true else
    mulCheck w (project c.length a) (project c.length b) c

theorem projectedMulCheck_sound {w : ℕ} {a b c : List ℕ} (hc : projectedMulCheck w a b c = true)
    {i j : ℕ} (hi : i<a.length) (hj : j<b.length) (hL : 0<c.length) :
    a[i]*b[j]≤c[(i+j)%c.length]'(Nat.mod_lt _ hL) := by
  unfold projectedMulCheck at hc
  split at hc
  · rename_i h
    exact (Nat.mul_le_mul (le_rowMax (List.getElem_mem hi)) (le_rowMax (List.getElem_mem hj))).trans
      (h.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ hL))))
  · let L:=c.length
    have hpi : i%L<(project L a).length := by rw [project_length]; exact Nat.mod_lt _ hL
    have hpj : j%L<(project L b).length := by rw [project_length]; exact Nat.mod_lt _ hL
    have hprod := (Nat.mul_le_mul (project_bound hL hi) (project_bound hL hj)).trans (mulCheck_sound hc hpi hpj hL)
    have hh : c[(i%L+j%L)%c.length]'(Nat.mod_lt _ hL)=c[(i+j)%c.length]'(Nat.mod_lt _ hL) := by
      congr 1
      exact (Nat.add_mod i j c.length).symm
    exact hprod.trans_eq hh

def groupCheck (w e : ℕ) (A B C : List ℕ) : Bool :=
  decide (A.length=3^e) && decide (B.length=3^e) && decide (C.length=3^e) &&
  decide ((A[0]?.getD 0)*rowMax B ≤ C[0]?.getD 0) &&
  decide (rowMax A*(B[0]?.getD 0) ≤ C[0]?.getD 0) &&
  (List.range e).all fun v => (List.range e).all fun u =>
    let a := groupValues e v A
    let b := groupValues e u B
    let t := v+u
    if e≤t then decide (rowMax a*rowMax b≤C[0]?.getD 0) else
      projectedMulCheck w a b (groupValues e t C)

def Covers (e : ℕ) : Prop := ∀ r<3^e, r≠0 → ∃ v<e, ∃ j<groupLen e v, residue e v j=r

def Periods (e : ℕ) : Prop := ∀ v<e, 2^(groupLen e v)%3^(e-v)=1

theorem groupCheck_sound {w e : ℕ} {A B C : List ℕ} (hcov : Covers e) (hper : Periods e)
    (hc : groupCheck w e A B C = true) {r s : ℕ} (hr : r<A.length) (hs : s<B.length) (hC : 0<C.length) :
    A[r]*B[s]≤C[(r*s)%C.length]'(Nat.mod_lt _ hC) := by
  simp only [groupCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hcLen⟩,hza⟩,hzb⟩,hall⟩ := hc
  by_cases rz : r=0
  · subst r
    simp only [Nat.zero_mul,Nat.zero_mod]
    rw [List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hC] at hza
    simp only [Option.getD_some] at hza
    exact (Nat.mul_le_mul_left _ (le_rowMax (List.getElem_mem hs))).trans hza
  by_cases sz : s=0
  · subst s
    simp only [Nat.mul_zero,Nat.zero_mod]
    rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem hC] at hzb
    simp only [Option.getD_some] at hzb
    exact (Nat.mul_le_mul_right _ (le_rowMax (List.getElem_mem hr))).trans hzb
  obtain ⟨v,hv,i,hi,he₁⟩ := hcov r (by omega) rz
  obtain ⟨u,hu,j,hj,he₂⟩ := hcov s (by omega) sz
  have hblock := List.all_eq_true.mp (List.all_eq_true.mp hall v (List.mem_range.mpr hv)) u (List.mem_range.mpr hu)
  let a := groupValues e v A
  let b := groupValues e u B
  let t := v+u
  have hia : i<a.length := by dsimp [a]; rwa [groupValues_length]
  have hjb : j<b.length := by dsimp [b]; rwa [groupValues_length]
  have hg₁ : a[i] = A[r] := by
    dsimp [a]
    have hh := groupValues_get ha hv hi
    refine hh.trans ?_
    congr 1
  have hg₂ : b[j] = B[s] := by
    dsimp [b]
    have hh := groupValues_get hb hu hj
    refine hh.trans ?_
    congr 1
  by_cases hzero : e≤t
  · change (if e≤t then _ else _) = true at hblock
    rw [if_pos hzero,decide_eq_true_eq,List.getElem?_eq_getElem hC] at hblock
    simp only [Option.getD_some] at hblock
    have hz := residue_mul_zero (i:=i) (j:=j) hzero
    rw [he₁,he₂,←hcLen] at hz
    have hh := (Nat.mul_le_mul (le_rowMax (List.getElem_mem hia)) (le_rowMax (List.getElem_mem hjb))).trans hblock
    rw [hg₁,hg₂] at hh
    calc
      A[r]*B[s] ≤ C[0] := hh
      _ = C[(r*s)%C.length]'(Nat.mod_lt _ hC) := by congr 1; exact hz.symm
  · have ht : t<e := by omega
    change (if e≤t then _ else _) = true at hblock
    rw [if_neg hzero] at hblock
    let L := groupLen e t
    have hL : 0<L := by dsimp [L,groupLen]; positivity
    let c := groupValues e t C
    have hcl : c.length=L := groupValues_length _ _ _
    have hcp : 0<c.length := by omega
    have hprod := projectedMulCheck_sound hblock hia hjb hcp
    rw [hg₁,hg₂] at hprod
    have hg : c[(i+j)%c.length]'(Nat.mod_lt _ hcp) =
        C[residue e t ((i+j)%L)]'(by rw [hcLen]; exact residue_lt (Nat.le_of_lt ht)) := by
      have hh := groupValues_get (j:=(i+j)%L) hcLen ht (Nat.mod_lt _ hL)
      calc
        c[(i+j)%c.length]'(Nat.mod_lt _ hcp) = c[(i+j)%L]'(by rw [hcl]; exact Nat.mod_lt _ hL) := by congr 1; rw [hcl]
        _ = _ := hh
    change A[r]*B[s] ≤ c[(i+j)%c.length]'(Nat.mod_lt _ hcp) at hprod
    rw [hg] at hprod
    have hz := residue_mul (i:=i) (j:=j) ht (hper t ht)
    rw [he₁,he₂,←hcLen] at hz
    calc
      A[r]*B[s] ≤ C[residue e t ((i+j)%L)]'(by rw [hcLen]; exact residue_lt (Nat.le_of_lt ht)) := hprod
      _ = C[(r*s)%C.length]'(Nat.mod_lt _ hC) := by congr 1; exact hz.symm

end GroupedMod

namespace PackedVec
open PackedBounds

lemma pack_get (w : ℕ) (xs : List ℕ) (h : ∀ x∈xs, x < 2^(w+1)) (i : ℕ) (hi : i<xs.length) :
    (pack w xs / 2^((w+1)*i))%2^(w+1)=xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y∈xs, y < 2^(w+1) := fun y hy => h y (by simp [hy])
    cases i with
    | zero => simp [pack,Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^((w+1)*i)),←Nat.div_div_eq_div_mul,pack,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hx,add_zero]
      exact ih ht i (by simpa using hi)

structure Vec (w : ℕ) where
  vals : List ℕ
  p : ℕ
  maskP : ℕ
  mx : ℕ
  mn : ℕ
  len : ℕ
  hp : p=pack w vals
  hm : maskP=pack w (vals.map mask)
  hx : mx=rowMax vals
  hn : mn=rowMin vals
  hl : len=vals.length

def make (w : ℕ) (xs : List ℕ) : Vec w := ⟨xs,pack w xs,pack w (xs.map mask),rowMax xs,rowMin xs,xs.length,rfl,rfl,rfl,rfl,rfl⟩

def digit {w : ℕ} (v : Vec w) (i : ℕ) : ℕ := (v.p >>> ((w+1)*i))%2^(w+1)

lemma digit_eq {w : ℕ} (v : Vec w) (h : v.mx<2^w) (i : ℕ) (hi : i<v.len) :
    digit v i=v.vals[i]'(by rw [←v.hl]; exact hi) := by
  unfold digit
  rw [v.hp,Nat.shiftRight_eq_div_pow]
  exact pack_get w v.vals (fun x hx => (le_rowMax hx).trans_lt ((v.hx ▸ h).trans (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : w<w+1)))) i (by rw [←v.hl]; exact hi)

def mulOne {w : ℕ} (a r : ℕ) (B C : Vec w) : Bool :=
  if a*B.mx≤C.mn then true else
    let g:=guards w B.len
    ((g+rotPacked w C.len C.p r-a*B.p)&&&g)==g

def addOne {w : ℕ} (a r : ℕ) (B C : Vec w) : Bool :=
  if a+B.mx≤C.mn then true else
    let g:=guards w B.len
    ((g+rotPacked w C.len C.p r-(B.p+a*B.maskP))&&&g)==g

lemma mulOne_eq {w : ℕ} (a r : ℕ) (B C : Vec w) : mulOne a r B C=PackedBounds.mulOne w a r B.vals C.vals := by
  unfold mulOne PackedBounds.mulOne
  rw [B.hx,C.hn,B.hl,C.hl,C.hp,B.hp]
lemma addOne_eq {w : ℕ} (a r : ℕ) (B C : Vec w) : addOne a r B C=PackedBounds.addOne w a r B.vals C.vals := by
  unfold addOne PackedBounds.addOne
  rw [B.hx,C.hn,B.hl,C.hl,C.hp,B.hp,B.hm]

def mulCheck {w : ℕ} (A B C : Vec w) : Bool :=
  decide (A.len=C.len) && decide (B.len=C.len) &&
  decide (A.mx<2^w) && decide (A.mx*B.mx<2^w) && decide (C.mx<2^w) &&
  (if A.mx*B.mx≤C.mn then true else (List.range C.len).all fun r => mulOne (digit A r) r B C)

def addCheck {w : ℕ} (A B C : Vec w) : Bool :=
  decide (A.len=C.len) && decide (B.len=C.len) &&
  decide (A.mx<2^w) && decide (A.mx+B.mx<2^w) && decide (C.mx<2^w) &&
  (if A.mx+B.mx≤C.mn then true else (List.range C.len).all fun r => let a:=digit A r; if a=0 then true else addOne a r B C)

/-- Same verified check, with no list indexing or reconstruction in the packed comparison loop. -/
theorem mulCheck_implies {w : ℕ} (A B C : Vec w) (hc : mulCheck A B C = true) :
    PackedBounds.mulCheck w A.vals B.vals C.vals = true := by
  simp only [mulCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hA⟩,hab⟩,hC⟩,h⟩ := hc
  simp only [PackedBounds.mulCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [←A.hl,←C.hl]; exact ha,by rw [←B.hl,←C.hl]; exact hb⟩,
    by rw [←A.hx,←B.hx]; exact hab⟩,by rw [←C.hx]; exact hC⟩,?_⟩
  rw [←A.hx,←B.hx,←C.hn,←C.hl]
  split at h
  · rename_i hmax
    rw [if_pos hmax]
  · split
    · rfl
    · apply List.all_eq_true.mpr
      intro r hr
      have hrow := List.all_eq_true.mp h r hr
      have hri : r<A.len := by rw [ha]; exact List.mem_range.mp hr
      rw [digit_eq A hA r hri,mulOne_eq] at hrow
      rw [List.getElem?_eq_getElem (by rw [←A.hl]; exact hri),Option.getD_some]
      exact hrow

theorem addCheck_implies {w : ℕ} (A B C : Vec w) (hc : addCheck A B C = true) :
    PackedBounds.addCheck w A.vals B.vals C.vals = true := by
  simp only [addCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hA⟩,hab⟩,hC⟩,h⟩ := hc
  simp only [PackedBounds.addCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [←A.hl,←C.hl]; exact ha,by rw [←B.hl,←C.hl]; exact hb⟩,
    by rw [←A.hx,←B.hx]; exact hab⟩,by rw [←C.hx]; exact hC⟩,?_⟩
  rw [←A.hx,←B.hx,←C.hn,←C.hl]
  split at h
  · rename_i hmax
    rw [if_pos hmax]
  · split
    · rfl
    · apply List.all_eq_true.mpr
      intro r hr
      have hrow := List.all_eq_true.mp h r hr
      have hri : r<A.len := by rw [ha]; exact List.mem_range.mp hr
      rw [List.getElem?_eq_getElem (by rw [←A.hl]; exact hri),Option.getD_some]
      rw [digit_eq A hA r hri] at hrow
      by_cases hz : A.vals[r]'(by rw [←A.hl]; exact hri)=0
      · simp [hz]
      · simp only [if_neg hz,addOne_eq] at hrow ⊢
        exact hrow

end PackedVec
namespace PreparedGroups
open CyclicThree GroupedMod PackedBounds

structure GData (w e : ℕ) where
  raw : PackedVec.Vec w
  gs : Array (PackedVec.Vec w)
  correct : ∀ v : Fin e, (gs[v.val]?.getD (PackedVec.make w [])).vals = groupValues e v.val raw.vals

def gv {w e : ℕ} (g : GData w e) (v : ℕ) : PackedVec.Vec w := g.gs[v]?.getD (PackedVec.make w [])
lemma gv_eq {w e : ℕ} (g : GData w e) {v : ℕ} (hv : v<e) : (gv g v).vals = groupValues e v g.raw.vals := g.correct ⟨v,hv⟩

structure PData (w e : ℕ) where
  group : GData w e
  ps : Array (Array (PackedVec.Vec w))
  correct : ∀ v t : Fin e, v.val≤t.val →
    ((ps[v.val]?.getD #[])[t.val]?.getD (PackedVec.make w [])).vals =
      project (groupLen e t.val) (gv group v.val).vals

def pv {w e : ℕ} (p : PData w e) (v t : ℕ) : PackedVec.Vec w := (p.ps[v]?.getD #[])[t]?.getD (PackedVec.make w [])
lemma pv_eq {w e : ℕ} (p : PData w e) {v t : ℕ} (hv : v<e) (ht : t<e) (hvt : v≤t) :
    (pv p v t).vals = project (groupLen e t) (gv p.group v).vals := p.correct ⟨v,hv⟩ ⟨t,ht⟩ hvt

def preparedGroupCheck {w e : ℕ} (A B : PData w e) (C : GData w e) : Bool :=
  decide (A.group.raw.len=3^e) && decide (B.group.raw.len=3^e) && decide (C.raw.len=3^e) &&
  decide ((A.group.raw.vals[0]?.getD 0)*B.group.raw.mx≤C.raw.vals[0]?.getD 0) &&
  decide (A.group.raw.mx*(B.group.raw.vals[0]?.getD 0)≤C.raw.vals[0]?.getD 0) &&
  (List.range e).all fun v => (List.range e).all fun u =>
    let a := gv A.group v
    let b := gv B.group u
    let t := v+u
    if e≤t then decide (a.mx*b.mx≤C.raw.vals[0]?.getD 0) else
      let c := gv C t
      if a.mx*b.mx≤c.mn then true else PackedVec.mulCheck (pv A v t) (pv B u t) c

theorem preparedGroupCheck_implies {w e : ℕ} (A B : PData w e) (C : GData w e)
    (hc : preparedGroupCheck A B C=true) : GroupedMod.groupCheck w e A.group.raw.vals B.group.raw.vals C.raw.vals=true := by
  simp only [preparedGroupCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hcLen⟩,hza⟩,hzb⟩,hall⟩ := hc
  simp only [GroupedMod.groupCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨by rw [←A.group.raw.hl]; exact ha,by rw [←B.group.raw.hl]; exact hb⟩,
    by rw [←C.raw.hl]; exact hcLen⟩,by rw [←B.group.raw.hx]; exact hza⟩,by rw [←A.group.raw.hx]; exact hzb⟩,?_⟩
  apply List.all_eq_true.mpr
  intro v hv
  apply List.all_eq_true.mpr
  intro u hu
  have hv' := List.mem_range.mp hv
  have hu' := List.mem_range.mp hu
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall v hv) u hu
  by_cases hzero : e≤v+u
  · rw [if_pos hzero] at h ⊢
    simp only [decide_eq_true_eq] at h ⊢
    rw [(gv A.group v).hx,(gv B.group u).hx,gv_eq A.group hv',gv_eq B.group hu'] at h
    exact h
  · rw [if_neg hzero] at h ⊢
    have ht : v+u<e := by omega
    unfold GroupedMod.projectedMulCheck
    rw [←gv_eq A.group hv',←gv_eq B.group hu',←gv_eq C ht]
    rw [←(gv A.group v).hx,←(gv B.group u).hx,←(gv C (v+u)).hn]
    split at h
    · rename_i hmax
      rw [if_pos hmax]
    · rename_i hmax
      rw [if_neg hmax]
      have hh := PackedVec.mulCheck_implies _ _ _ h
      rw [pv_eq A hv' ht (by omega),pv_eq B hu' ht (by omega)] at hh
      -- target group length equals the projected cyclic period
      have hlen : (gv C (v+u)).vals.length=groupLen e (v+u) := by rw [gv_eq C ht,groupValues_length]
      rw [hlen]
      exact hh

end PreparedGroups
namespace PeriodicMasked
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {x y a b} : Reachable x a → Reachable y b → Reachable (x+y) (a+b)
  | mul {x y a b} : Reachable x a → Reachable y b → Reachable (x*y) (a+b)

theorem pos {x k : ℕ} (h : Reachable x k) : 0 < x := by
  induction h with
  | one => decide
  | add _ _ ha hb => omega
  | mul _ _ ha hb => exact Nat.mul_pos ha hb

theorem costpos {x k : ℕ} (h : Reachable x k) : 0 < k := by
  induction h with
  | one => decide
  | add _ _ ha hb => omega
  | mul _ _ ha hb => omega

abbrev T := Array (Array ℕ)
def idx (B k : ℕ) := if k < B then k else B + (k-B)%3

def U (B : ℕ) (t : T) (k r : ℕ) : ℕ :=
  3^((k-B)/3) * (t[idx B k]?.getD #[])[r]?.getD 0

lemma scale {B k : ℕ} (t : T) (r : ℕ) (h : B ≤ k) : U B t (k+3) r = 3 * U B t k r := by
  have hd : (k+3-B)/3 = (k-B)/3+1 := by omega
  have hi : idx B (k+3) = idx B k := by unfold idx; split <;> split <;> omega
  unfold U
  rw [hd, hi, pow_succ]
  ac_rfl

def checkPair (m B : ℕ) (t : T) (a b r s : ℕ) : Bool :=
  if U B t a r=0 ∨ U B t b s=0 then true else
  decide (U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m)) &&
  decide (U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m))

def checkCost (m B : ℕ) (t : T) (a b : ℕ) : Bool :=
  (List.range m).all fun r => (List.range m).all fun s => checkPair m B t a b r s

def dominated (B : ℕ) (t : T) (a b r : ℕ) : Prop :=
  B+3 ≤ a+b ∧ 3≤a ∧ U B t a r ≤ 3*U B t (a-3) r

def Small (m B : ℕ) (t : T) : Prop :=
  ∀ a b r s, a ≤ b → b ≤ B+2 → r<m → s<m → 0<U B t a r → 0<U B t b s →
      ¬ dominated B t a b r → ¬ dominated B t b a s →
      U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m) ∧
      U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m)

lemma checkCost_sound {m B a b : ℕ} {t : T} (hc : checkCost m B t a b = true) {r s : ℕ}
    (hr : r<m) (hs : s<m) (h₁ : 0<U B t a r) (h₂ : 0<U B t b s) :
    U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m) ∧
      U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m) := by
  unfold checkCost at hc
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc r (List.mem_range.mpr hr)) s (List.mem_range.mpr hs)
  simp only [checkPair, if_neg (show ¬ (U B t a r=0 ∨ U B t b s=0) by omega), Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Once the finite closure conditions are checked, the bound is valid at every cost. -/
theorem pair_closed {m B : ℕ} {t : T} (hc : Small m B t) (a b r s : ℕ)
    (hr : r<m) (hs : s<m) (ha : 0<U B t a r) (hb : 0<U B t b s) :
    U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m) ∧
    U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m) := by
  generalize he : a+b = n
  induction n using Nat.strong_induction_on generalizing a b r s with
  | h n ih =>
    rw [← he]
    by_cases A : dominated B t a b r
    · obtain ⟨hcost,h3,hdom⟩ := A
      have ra : a = (a-3)+3 := by omega
      have rn : a+b = ((a-3)+b)+3 := by omega
      have Ra := hdom
      have Rn₁ := scale t ((r+s)%m) (show B ≤ (a-3)+b by omega)
      have Rn₂ := scale t ((r*s)%m) (show B ≤ (a-3)+b by omega)
      rw [←rn] at Rn₁ Rn₂
      have hsub : 0<U B t (a-3) r := by omega
      obtain ⟨h₁,h₂⟩ := ih ((a-3)+b) (by omega) (a-3) b r s hr hs hsub hb rfl
      constructor
      · rw [Rn₁]; omega
      · rw [Rn₂]; exact (Nat.mul_le_mul_right _ Ra).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h₂)
    by_cases J : dominated B t b a s
    · obtain ⟨hcost,h3,hdom⟩ := J
      have rb : b = (b-3)+3 := by omega
      have rn : a+b = (a+(b-3))+3 := by omega
      have Rb := hdom
      have Rn₁ := scale t ((r+s)%m) (show B ≤ a+(b-3) by omega)
      have Rn₂ := scale t ((r*s)%m) (show B ≤ a+(b-3) by omega)
      rw [←rn] at Rn₁ Rn₂
      have hsub : 0<U B t (b-3) s := by omega
      obtain ⟨h₁,h₂⟩ := ih (a+(b-3)) (by omega) a (b-3) r s hr hs ha hsub rfl
      constructor
      · rw [Rn₁]; omega
      · rw [Rn₂]; exact (Nat.mul_le_mul_left _ Rb).trans (by rw [←Nat.mul_assoc,Nat.mul_comm (U B t a r) 3,Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h₂)
    have Ab : a ≤ B+2 := by
      by_contra! h
      have hsc := scale t r (show B ≤ a-3 by omega)
      rw [←show a = (a-3)+3 by omega] at hsc
      exact A ⟨by omega,by omega,le_of_eq hsc⟩
    have Bb : b ≤ B+2 := by
      by_contra! h
      have hsc := scale t s (show B ≤ b-3 by omega)
      rw [←show b = (b-3)+3 by omega] at hsc
      exact J ⟨by omega,by omega,le_of_eq hsc⟩
    rcases le_total a b with h|h
    · exact hc a b r s h Bb hr hs ha hb A J
    · simpa [Nat.add_comm, Nat.mul_comm] using hc b a s r h Ab hs hr hb ha J A

theorem bound {m B : ℕ} {t : T} (hc : Small m B t) (hm : 0<m) (hbase : 1≤U B t 1 (1%m)) {x k : ℕ}
    (hr : Reachable x k) : x ≤ U B t k (x%m) := by
  induction hr with
  | one => exact hbase
  | @add x y a b hx hy ihx ihy =>
    have H := pair_closed hc a b (x%m) (y%m) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (lt_of_lt_of_le (pos hx) ihx) (lt_of_lt_of_le (pos hy) ihy)
    rw [Nat.add_mod]
    exact (Nat.add_le_add ihx ihy).trans H.1
  | @mul x y a b hx hy ihx ihy =>
    have H := pair_closed hc a b (x%m) (y%m) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (lt_of_lt_of_le (pos hx) ihx) (lt_of_lt_of_le (pos hy) ihy)
    rw [Nat.mul_mod]
    exact (Nat.mul_le_mul ihx ihy).trans H.2
end PeriodicMasked
namespace PackedPeriodic
open PackedBounds CyclicThree GroupedMod PeriodicMasked
set_option maxRecDepth 24000 in
def tr0 : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr1 : Array Nat := #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr2 : Array Nat := #[0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr3 : Array Nat := #[0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr4 : Array Nat := #[0, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr5 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr6 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr7 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr8 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr9 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 0, 24, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr10 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 24, 25, 26, 27, 28, 0, 30, 0, 32, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr11 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0, 42, 0, 0, 45, 0, 0, 48, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr12 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 0, 48, 49, 50, 51, 52, 0, 54, 55, 56, 57, 0, 0, 60, 0, 0, 63, 64, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr13 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 0, 60, 61, 62, 63, 64, 65, 66, 0, 68, 0, 70, 0, 72, 73, 74, 75, 76, 0, 78, 0, 80, 81, 82, 0, 84, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr14 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 0, 90, 91, 92, 93, 0, 95, 96, 97, 98, 99, 100, 0, 102, 0, 104, 105, 0, 0, 108, 109, 110, 111, 112, 0, 114, 0, 0, 117, 0, 0, 120, 0, 0, 0, 0, 0, 126, 0, 128, 0, 0, 0, 0, 0, 0, 135, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr15 : Array Nat := #[243, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 0, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 0, 132, 133, 0, 135, 136, 0, 138, 0, 140, 0, 0, 0, 144, 145, 146, 147, 148, 0, 150, 0, 152, 153, 0, 0, 156, 0, 0, 0, 160, 0, 162, 163, 164, 165, 0, 0, 168, 0, 0, 171, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 189, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 24000 in
def tr16 : Array Nat := #[243, 244, 2, 246, 4, 5, 6, 7, 8, 252, 10, 11, 12, 256, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 270, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 288, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 324, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 0, 168, 169, 170, 171, 172, 0, 174, 175, 176, 0, 0, 0, 180, 181, 182, 183, 184, 185, 186, 0, 0, 189, 190, 0, 192, 193, 194, 195, 196, 0, 198, 0, 200, 0, 0, 0, 204, 0, 0, 0, 208, 0, 210, 0, 0, 0, 0, 0, 216, 217, 218, 219, 220, 0, 222, 0, 224, 225, 0, 0, 228, 0, 0, 0, 0, 0, 234, 0, 0, 0, 0, 0, 240, 0, 0]
set_option maxRecDepth 24000 in
def tr17 : Array Nat := #[486, 244, 245, 246, 247, 248, 249, 250, 8, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 19, 20, 264, 22, 266, 24, 25, 26, 270, 271, 272, 273, 31, 275, 276, 34, 35, 279, 280, 38, 39, 40, 41, 285, 43, 44, 288, 289, 290, 291, 292, 50, 294, 52, 296, 297, 55, 56, 300, 58, 59, 60, 304, 62, 306, 64, 65, 66, 67, 68, 312, 70, 71, 315, 73, 74, 75, 76, 320, 78, 79, 80, 324, 325, 326, 327, 328, 86, 330, 88, 89, 333, 91, 92, 336, 94, 95, 96, 97, 98, 342, 100, 101, 102, 103, 104, 105, 106, 107, 351, 109, 110, 111, 112, 113, 114, 115, 116, 360, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 378, 136, 137, 138, 139, 140, 384, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 405, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 0, 180, 181, 182, 183, 184, 185, 186, 187, 188, 432, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 0, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 0, 228, 229, 230, 231, 232, 0, 234, 235, 236, 237, 238, 0, 240, 241, 242]
set_option maxRecDepth 24000 in
def tr18 : Array Nat := #[729, 487, 488, 489, 247, 248, 492, 250, 251, 495, 253, 254, 255, 256, 257, 258, 259, 260, 504, 262, 20, 264, 265, 266, 267, 268, 512, 513, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 40, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 540, 298, 56, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 68, 312, 313, 314, 315, 316, 74, 318, 76, 320, 321, 322, 323, 567, 325, 326, 327, 328, 329, 330, 331, 332, 576, 334, 92, 336, 337, 338, 339, 340, 98, 342, 343, 344, 345, 103, 104, 348, 106, 350, 351, 352, 110, 354, 112, 113, 357, 115, 116, 360, 361, 362, 363, 364, 365, 366, 124, 368, 369, 370, 128, 372, 130, 131, 375, 133, 134, 378, 379, 380, 381, 139, 140, 384, 385, 386, 387, 388, 146, 390, 148, 392, 150, 151, 152, 396, 154, 155, 399, 400, 158, 159, 160, 161, 648, 406, 164, 408, 166, 410, 168, 169, 170, 414, 172, 416, 174, 175, 176, 420, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 432, 433, 434, 435, 436, 194, 438, 196, 440, 441, 199, 200, 444, 202, 203, 204, 448, 206, 450, 208, 209, 210, 211, 212, 456, 214, 215, 459, 217, 218, 219, 220, 221, 222, 223, 224, 468, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 480, 238, 239, 240, 241, 242]
set_option maxRecDepth 24000 in
def tr19 : Array Nat := #[972, 730, 488, 732, 490, 248, 492, 493, 494, 738, 496, 254, 498, 256, 500, 258, 259, 260, 504, 505, 506, 507, 508, 266, 510, 511, 512, 756, 514, 272, 516, 274, 518, 276, 520, 278, 522, 280, 281, 768, 283, 284, 528, 286, 287, 288, 532, 290, 291, 292, 293, 294, 295, 296, 540, 541, 542, 543, 544, 545, 546, 304, 305, 549, 550, 308, 552, 310, 311, 555, 313, 314, 558, 316, 560, 318, 319, 320, 321, 322, 323, 810, 568, 326, 570, 328, 329, 330, 574, 332, 576, 577, 578, 579, 580, 338, 582, 340, 584, 585, 343, 344, 588, 346, 104, 348, 592, 350, 594, 352, 353, 354, 355, 356, 600, 358, 116, 360, 361, 362, 363, 364, 608, 366, 367, 368, 612, 370, 371, 372, 373, 374, 375, 376, 377, 864, 379, 380, 624, 382, 140, 384, 385, 386, 630, 388, 389, 390, 391, 392, 393, 394, 395, 396, 640, 398, 399, 400, 401, 402, 403, 404, 648, 649, 650, 651, 652, 410, 654, 412, 656, 657, 415, 416, 660, 418, 176, 420, 421, 422, 666, 424, 425, 426, 427, 185, 672, 430, 188, 675, 433, 434, 435, 436, 437, 438, 439, 440, 684, 442, 200, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 211, 455, 456, 457, 458, 702, 460, 218, 462, 220, 464, 465, 223, 224, 468, 469, 470, 471, 472, 230, 474, 475, 476, 720, 235, 236, 480, 481, 482, 483, 484, 485]
set_option maxRecDepth 24000 in
def tr20 : Array Nat := #[1458, 973, 974, 975, 976, 491, 978, 736, 494, 981, 739, 740, 984, 499, 500, 744, 502, 260, 990, 505, 506, 750, 508, 509, 510, 511, 512, 999, 757, 758, 759, 760, 518, 762, 763, 521, 1008, 523, 524, 768, 769, 770, 771, 772, 530, 774, 532, 776, 777, 292, 536, 780, 1024, 539, 1026, 784, 542, 543, 544, 545, 546, 547, 548, 792, 550, 551, 552, 553, 554, 798, 556, 800, 558, 559, 560, 561, 562, 320, 564, 565, 323, 1296, 811, 812, 813, 571, 815, 816, 574, 575, 819, 820, 578, 579, 580, 581, 825, 583, 584, 828, 586, 344, 588, 832, 590, 591, 592, 593, 1080, 595, 596, 840, 598, 356, 600, 601, 602, 603, 604, 605, 606, 364, 608, 609, 610, 368, 855, 613, 614, 615, 616, 374, 618, 376, 620, 864, 865, 866, 867, 868, 626, 870, 628, 872, 873, 631, 632, 876, 391, 635, 636, 880, 395, 882, 640, 641, 642, 400, 644, 888, 646, 404, 1134, 649, 650, 651, 652, 896, 654, 655, 656, 900, 658, 416, 660, 661, 662, 663, 664, 665, 1152, 667, 668, 912, 427, 428, 672, 673, 674, 918, 676, 434, 678, 679, 680, 438, 439, 440, 684, 685, 686, 687, 688, 446, 690, 448, 449, 936, 451, 452, 696, 454, 455, 456, 700, 458, 945, 703, 704, 705, 463, 464, 708, 466, 224, 711, 469, 470, 714, 715, 473, 960, 475, 476, 720, 721, 722, 723, 724, 725, 726, 484, 728]
set_option maxRecDepth 24000 in
def tr21 : Array Nat := #[2187, 1459, 1460, 1461, 976, 1220, 1464, 979, 980, 1467, 982, 740, 984, 985, 986, 1230, 988, 746, 1476, 991, 992, 993, 751, 752, 996, 754, 755, 1728, 1000, 758, 1002, 760, 761, 1248, 763, 764, 1008, 1009, 1010, 1011, 1012, 770, 1014, 1015, 1016, 1260, 775, 776, 1020, 778, 1022, 780, 1024, 1025, 1512, 1027, 1028, 1029, 544, 788, 1032, 790, 791, 1035, 1036, 1280, 795, 796, 1040, 798, 799, 800, 1044, 1045, 803, 804, 805, 806, 1536, 808, 566, 1539, 1297, 1298, 1299, 1300, 815, 1302, 817, 1304, 1305, 820, 1064, 1308, 1066, 824, 825, 1312, 584, 1314, 829, 830, 831, 832, 833, 1320, 592, 836, 1323, 1081, 1082, 1083, 1084, 1085, 1086, 844, 1088, 1332, 1090, 848, 1092, 850, 608, 1095, 610, 854, 1098, 856, 1100, 1344, 616, 860, 1104, 619, 620, 1350, 865, 866, 1110, 868, 869, 870, 871, 872, 1116, 874, 875, 876, 1120, 878, 879, 880, 881, 1368, 883, 884, 885, 643, 644, 888, 889, 890, 1620, 1135, 1136, 1137, 652, 896, 1140, 1141, 656, 1143, 901, 902, 903, 904, 1148, 906, 664, 665, 1152, 1153, 1154, 1155, 1156, 914, 1158, 916, 1160, 1404, 919, 920, 1164, 679, 680, 924, 1168, 440, 1170, 928, 686, 930, 931, 689, 1176, 691, 935, 936, 937, 938, 939, 940, 1184, 942, 700, 944, 1188, 946, 704, 948, 949, 950, 708, 952, 710, 1440, 712, 470, 1200, 715, 716, 960, 961, 962, 963, 964, 965, 966, 724, 968, 969, 970, 728]
set_option maxRecDepth 24000 in
def tr22 : Array Nat := #[2916, 2188, 1946, 2190, 1948, 1220, 1950, 1708, 1952, 2196, 1468, 1226, 1956, 1228, 1472, 1230, 1231, 1232, 1962, 1477, 1478, 1722, 1480, 995, 1968, 1240, 1241, 2214, 1729, 1730, 1731, 1732, 1004, 1734, 1249, 1736, 1980, 1252, 1010, 1740, 1012, 1256, 1500, 1744, 1016, 1746, 1261, 1262, 1263, 1264, 1265, 1752, 1267, 1025, 1998, 1513, 1514, 1515, 1516, 1760, 1518, 1519, 1520, 1764, 1036, 1280, 1524, 1282, 1526, 1284, 1285, 1043, 2016, 1288, 1046, 1776, 1048, 1292, 1536, 1537, 1538, 2268, 1540, 1298, 1542, 1300, 1544, 1302, 1303, 1304, 1548, 1792, 1064, 1308, 1552, 1310, 1554, 1312, 1313, 1800, 1558, 1316, 1560, 1075, 2048, 1320, 1321, 1322, 2052, 1324, 1568, 1326, 1084, 1328, 1086, 1330, 1088, 2304, 1333, 1334, 1335, 1336, 1094, 1824, 1096, 854, 1584, 1099, 1100, 1344, 1345, 1346, 1347, 1348, 1106, 1836, 1351, 1352, 1596, 1111, 1355, 1356, 1600, 1358, 1359, 1360, 1118, 1119, 1120, 1121, 1365, 880, 1124, 1368, 1369, 1370, 1371, 1372, 1130, 1374, 1375, 1376, 2592, 1621, 1622, 1623, 1624, 1625, 1626, 1141, 1142, 1872, 1630, 1145, 1632, 1147, 1148, 1635, 1150, 1394, 1638, 1153, 1640, 1155, 1156, 1400, 1158, 1159, 1160, 1890, 1405, 1406, 1650, 1408, 1166, 1410, 1168, 1169, 1656, 1171, 1172, 1416, 1417, 1175, 1176, 1177, 1664, 1665, 1180, 938, 1425, 1183, 1184, 1428, 1186, 1430, 2160, 1189, 1190, 1920, 1192, 950, 1680, 952, 1196, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1204, 1448, 1449, 1450, 1208, 1452, 1210, 968, 1455, 1456, 971]
set_option maxRecDepth 24000 in
def tr23 : Array Nat := #[4374, 2917, 2918, 2919, 2920, 2435, 2922, 1951, 1952, 2925, 2440, 1712, 2928, 2200, 1958, 2688, 1960, 1475, 2934, 1963, 1964, 2208, 1723, 1481, 1968, 1969, 1970, 2943, 2215, 1730, 2460, 1732, 1976, 2220, 1735, 1736, 2952, 1981, 1982, 1983, 1984, 1742, 1986, 1744, 1745, 2475, 1747, 1748, 1992, 1750, 1508, 1995, 1753, 2240, 3456, 1999, 2000, 2001, 1516, 1760, 2004, 1762, 1520, 2736, 1765, 1766, 2496, 1768, 1526, 1770, 1771, 1286, 2016, 2017, 2018, 2019, 2020, 1778, 2022, 2023, 2024, 3240, 2269, 2270, 2271, 2272, 2030, 2274, 2275, 1547, 2520, 2035, 1793, 2280, 1552, 2282, 2040, 1555, 1799, 2286, 2044, 1802, 2289, 1804, 2048, 2049, 2050, 1808, 3024, 2296, 2054, 2055, 2056, 1328, 2058, 1573, 1331, 2304, 2305, 2306, 2307, 2308, 1580, 2310, 1825, 2312, 2313, 2071, 2072, 2316, 2560, 1832, 1590, 2320, 1592, 2808, 2080, 1838, 1839, 1840, 1598, 2328, 1843, 1601, 2331, 1603, 2090, 1848, 1606, 2336, 1608, 1366, 1853, 2340, 1612, 1856, 3072, 1615, 1616, 1860, 1375, 1862, 3078, 2593, 2594, 2595, 2596, 1625, 2598, 1870, 2600, 2601, 1873, 1874, 2604, 2119, 1634, 1878, 2608, 1880, 2610, 2368, 1640, 1884, 2128, 1400, 2616, 1888, 2132, 2619, 1891, 1892, 1893, 1651, 2624, 1896, 1897, 1898, 2628, 1900, 1658, 2145, 1660, 1904, 1905, 1420, 1664, 2880, 1666, 1424, 2640, 1426, 1670, 2400, 1672, 1430, 2646, 2161, 2162, 2163, 2164, 2165, 2166, 1924, 2168, 2169, 2170, 1928, 2172, 1930, 1688, 2175, 2176, 1448, 2664, 1936, 2180, 1938, 1696, 1940, 2184, 1456, 1700]
set_option maxRecDepth 24000 in
def tr24 : Array Nat := #[6561, 4375, 4376, 4377, 3892, 3650, 4380, 3409, 3896, 4383, 2926, 2684, 3900, 3172, 3416, 3660, 3904, 2690, 4392, 2935, 2936, 3423, 2695, 2696, 3912, 2212, 2456, 4401, 2944, 2702, 2946, 2704, 2705, 3192, 2464, 2465, 3924, 2953, 2954, 3198, 2956, 3200, 3444, 2716, 2960, 3690, 2476, 2720, 3936, 2236, 2480, 2238, 2725, 2240, 4428, 3457, 3458, 3459, 3460, 1760, 3462, 2248, 3464, 3465, 2737, 2738, 3468, 2740, 2498, 2742, 3472, 2744, 3960, 2260, 2504, 2748, 2263, 2750, 3480, 2752, 2024, 5184, 3241, 3242, 3243, 3244, 3488, 3246, 2275, 3248, 3492, 3250, 2522, 3252, 2524, 2525, 3255, 2527, 2771, 3744, 2530, 3260, 3504, 2290, 2534, 3264, 2050, 2294, 3996, 3025, 3026, 3270, 3028, 2300, 3030, 3031, 3032, 3276, 3520, 2306, 3036, 3280, 3038, 2310, 3040, 2555, 3528, 2800, 2072, 3045, 2560, 2561, 3048, 2320, 2564, 3780, 3052, 2810, 2811, 2812, 2570, 3300, 2329, 2816, 4032, 2332, 2576, 2820, 2821, 2336, 3552, 2338, 2096, 3312, 2584, 2342, 3072, 3073, 3074, 3075, 3076, 2834, 4536, 3079, 3080, 3081, 2596, 2840, 3084, 3328, 2600, 3330, 3088, 2360, 2847, 2605, 2606, 2850, 2608, 2609, 3096, 3097, 3584, 2856, 2128, 2372, 2616, 2860, 3104, 4320, 2620, 2378, 3108, 2380, 2624, 3840, 2626, 2870, 3600, 2629, 3116, 3360, 2632, 2147, 3120, 2392, 2150, 2880, 4096, 2882, 2883, 2884, 2885, 2886, 2644, 2888, 4104, 2890, 2648, 3135, 3136, 2408, 2895, 2896, 2168, 2898, 2656, 2900, 2415, 2416, 2660, 2904, 2176, 2420, 4608, 2665, 2666, 2910, 2668, 2912, 2670, 2185, 2672]
set_option maxRecDepth 24000 in
def tr25 : Array Nat := #[8748, 6562, 5834, 6564, 5836, 4865, 5838, 5110, 5840, 6570, 4870, 4142, 5844, 4144, 3902, 4875, 3904, 5120, 5850, 4636, 4880, 5124, 3667, 4640, 5856, 3913, 4400, 6588, 4402, 4160, 5376, 3676, 3920, 3678, 3193, 3680, 5868, 3925, 3926, 4656, 3928, 3686, 4416, 3445, 3689, 4905, 3691, 3206, 3936, 4180, 3938, 4182, 3940, 3212, 5886, 4672, 4430, 4674, 3460, 3461, 4920, 3706, 3464, 5166, 3952, 3224, 4440, 3712, 3470, 6144, 3472, 3473, 5904, 3961, 3962, 3963, 3964, 2993, 3966, 3724, 3968, 6642, 5185, 5186, 5187, 5188, 3488, 5190, 3976, 5192, 5193, 3493, 3494, 5196, 4225, 3740, 3984, 5200, 3500, 5202, 3745, 3746, 3990, 3748, 3506, 5208, 4480, 4238, 6912, 3997, 3998, 3999, 4000, 5216, 4002, 3760, 3275, 5220, 3520, 4736, 4251, 3523, 3524, 3768, 3526, 4256, 5472, 4015, 3530, 5232, 4018, 3776, 4992, 4264, 3536, 5238, 4510, 3782, 3783, 3784, 3785, 3786, 3787, 3302, 4275, 5248, 4034, 4035, 4036, 3794, 4038, 4039, 4040, 5256, 3556, 3800, 4044, 3316, 4046, 4290, 4048, 3320, 6480, 4537, 4538, 4539, 4540, 4055, 4542, 4543, 4544, 5760, 4060, 3575, 4548, 3577, 4550, 5280, 3094, 2852, 5040, 3340, 4070, 4800, 3586, 3344, 4560, 4075, 3104, 5292, 4564, 4322, 4323, 4324, 4325, 4326, 3841, 4328, 4572, 4330, 4088, 4332, 3604, 3848, 4578, 4336, 3608, 4338, 4096, 4340, 4098, 3856, 4100, 4344, 3616, 3860, 6048, 4105, 4592, 4350, 4108, 4352, 4110, 3625, 4112, 5328, 2899, 3872, 4116, 4360, 3146, 3876, 2905, 3392, 4608, 4609, 4610, 4611, 4612, 3155, 4614, 3400, 4616]
set_option maxRecDepth 24000 in
def tr26 : Array Nat := #[13122, 8749, 8750, 8751, 8752, 7295, 8754, 6811, 7784, 8757, 7300, 5600, 8760, 6331, 6818, 7305, 7792, 5120, 8766, 5851, 5852, 6825, 5368, 4883, 7800, 6100, 6344, 8775, 6832, 6104, 7320, 5620, 7808, 5622, 5380, 5624, 8784, 5869, 5870, 6600, 5872, 4658, 6846, 5632, 5390, 8064, 5392, 4664, 7824, 5152, 4910, 5640, 4912, 5642, 8802, 5887, 5888, 7104, 5404, 5405, 5892, 4921, 5408, 6867, 5410, 5168, 6384, 4927, 4928, 6144, 6145, 6146, 7848, 6148, 5906, 6150, 5908, 6152, 6396, 5668, 5912, 9072, 6643, 6158, 6888, 6160, 5675, 6162, 5920, 5192, 7380, 5680, 4952, 6168, 5440, 6656, 7872, 5200, 5201, 6660, 6175, 6176, 5691, 4720, 5450, 5694, 5209, 5210, 8856, 6913, 6914, 6915, 6916, 5216, 6918, 5218, 6920, 6921, 5221, 6194, 6924, 7168, 5225, 5712, 6928, 4256, 6930, 5473, 5474, 5475, 5476, 5720, 6936, 6208, 5480, 8640, 5239, 5240, 6213, 4756, 6944, 6216, 5488, 4760, 7920, 5491, 5249, 7680, 5008, 5252, 5496, 5740, 4526, 7200, 5986, 5258, 6960, 6232, 5504, 6720, 4291, 5264, 10368, 6724, 6482, 6483, 6484, 6485, 6486, 4543, 6488, 6489, 6976, 8192, 6492, 5764, 5765, 6495, 6496, 5768, 6984, 5770, 6500, 5772, 5044, 5288, 6504, 5776, 5048, 8208, 5293, 5780, 6510, 5296, 5054, 6270, 5542, 6272, 7488, 6031, 5060, 5790, 6520, 5792, 7008, 4579, 4580, 6525, 5068, 5312, 6528, 5800, 4100, 5559, 4588, 5075, 7992, 6049, 6050, 6051, 6052, 4595, 6540, 6055, 6056, 9216, 5329, 5330, 6060, 5332, 6062, 5820, 6064, 5336, 6552, 5824, 7040, 6069, 5341, 4613, 6072, 5344, 6560]
set_option maxRecDepth 24000 in
def tr27 : Array Nat := #[19683, 13123, 13124, 13125, 11668, 10940, 13128, 10213, 11672, 13131, 9730, 8030, 11676, 9490, 10220, 10950, 11680, 8279, 13140, 9253, 9740, 10227, 8284, 8528, 11688, 7801, 8288, 13149, 8776, 9020, 9750, 7564, 7808, 8052, 10240, 8540, 11700, 9028, 9272, 9516, 9760, 7574, 10248, 6847, 7334, 10980, 9280, 10496, 11712, 8068, 7826, 8313, 8800, 8072, 13176, 8803, 8804, 9291, 8320, 8078, 10752, 8080, 7595, 10512, 7840, 7112, 8085, 7600, 6386, 8088, 7360, 7361, 11736, 8092, 7850, 8580, 7852, 8096, 9312, 6640, 7856, 13203, 9073, 9074, 9075, 9076, 8105, 9078, 9079, 9080, 9810, 8110, 7382, 9084, 7384, 9086, 8115, 9088, 8360, 11520, 7876, 8120, 9093, 7150, 7880, 9096, 8125, 7154, 11772, 9100, 9344, 10560, 8860, 6917, 9348, 6919, 6920, 10080, 6922, 6680, 9840, 8140, 7412, 9600, 6928, 7172, 10332, 6931, 7904, 9120, 6448, 8150, 8880, 6937, 7424, 11070, 8641, 9128, 12288, 8644, 8645, 8646, 7189, 8648, 11808, 8650, 7922, 8652, 7924, 7682, 8655, 8656, 7928, 9144, 7201, 8660, 8175, 8176, 7448, 8664, 7936, 7208, 13284, 10369, 10370, 10371, 10372, 8672, 10374, 7945, 10376, 10377, 7462, 8192, 10380, 8680, 7952, 8196, 10384, 7712, 10386, 8200, 6986, 8688, 6988, 7232, 10392, 7720, 8450, 12096, 8938, 8210, 8211, 9184, 10400, 8700, 7000, 8216, 10404, 8704, 7490, 8463, 7492, 7250, 7980, 8224, 7496, 10656, 8227, 5798, 10416, 7987, 8960, 8232, 8476, 8720, 13824, 8965, 7994, 7995, 7996, 7025, 7998, 6784, 8000, 9216, 10432, 9218, 9219, 9220, 7520, 9222, 6550, 9224, 10440, 6553, 7040, 9228, 9472, 6800, 8502, 9232, 7046]
set_option maxRecDepth 24000 in
def tr28 : Array Nat := #[26244, 19684, 17498, 19686, 17500, 14585, 17502, 15316, 17504, 19692, 14590, 10946, 17508, 12649, 13622, 14595, 15568, 12410, 17514, 13870, 14600, 15330, 11200, 12416, 17520, 12175, 12662, 19710, 13636, 10478, 14610, 10480, 15584, 12426, 10240, 10241, 17532, 13888, 11702, 12675, 11704, 10976, 13650, 10492, 10736, 15840, 11224, 10982, 15600, 11956, 12200, 15360, 12688, 10016, 17550, 13420, 13664, 13908, 12208, 11480, 14640, 10753, 11240, 15372, 15616, 11972, 11244, 11245, 10760, 13920, 11248, 12464, 17568, 11737, 11738, 13440, 11740, 8825, 13200, 10528, 11744, 20736, 13204, 13448, 13692, 12964, 12965, 12966, 10780, 12968, 16128, 12970, 10784, 12972, 10543, 9815, 15648, 12976, 11033, 12978, 11521, 13952, 11523, 16384, 11525, 12984, 11284, 11528, 17604, 11773, 11774, 12990, 11776, 12992, 14208, 11536, 10808, 13968, 12025, 11540, 11784, 13000, 10085, 11544, 10816, 10088, 13734, 10576, 10820, 13008, 10336, 11552, 12768, 10825, 9854, 16416, 11071, 10586, 12288, 12289, 12290, 13020, 12292, 10592, 15696, 11809, 12296, 12540, 11812, 11084, 12300, 12544, 11816, 14976, 12304, 12062, 12792, 10120, 11336, 11580, 11824, 13040, 18144, 13285, 13286, 14016, 12316, 11345, 13776, 11347, 12320, 14022, 11350, 10136, 12324, 10624, 11840, 13056, 10384, 11600, 14760, 12331, 11360, 11361, 10633, 9905, 12336, 10393, 10880, 15984, 13312, 12098, 15744, 12100, 10400, 12102, 12103, 12104, 13320, 10405, 12350, 13080, 12352, 12110, 11382, 12112, 9440, 18432, 10900, 10658, 12117, 10660, 10418, 12120, 10906, 10664, 17712, 13825, 13826, 13827, 13828, 12128, 13830, 10672, 13832, 13833, 11890, 11648, 13836, 14080, 10436, 12138, 13840, 10682, 13842, 11899, 10442, 12144, 12388, 10688, 13848, 13120, 14336]
set_option maxRecDepth 24000 in
def tr29 : Array Nat := #[39366, 26245, 26246, 26247, 26248, 21875, 26250, 20419, 23336, 26253, 21880, 16049, 26256, 18967, 20426, 21885, 23344, 16541, 26262, 18487, 19460, 20433, 16060, 13874, 23352, 18250, 18980, 26271, 20440, 17282, 21900, 18256, 23360, 24576, 16558, 17288, 26280, 18019, 18506, 18993, 19480, 14378, 20454, 17296, 16568, 23616, 17056, 17300, 23376, 15844, 15602, 17304, 16576, 15848, 26298, 17794, 17552, 18525, 18040, 17312, 19500, 15856, 15128, 20475, 15616, 15860, 16104, 17320, 20480, 16350, 17080, 16352, 23400, 17812, 18056, 18300, 18544, 15872, 19032, 14416, 19520, 26568, 20737, 20738, 20739, 20740, 15395, 20742, 15883, 20744, 21960, 17344, 18560, 20748, 20992, 15890, 23424, 20752, 16136, 20754, 15895, 14924, 16626, 16384, 17600, 20760, 16144, 17360, 26352, 17605, 17606, 18093, 17608, 20768, 18582, 15424, 16640, 20772, 16156, 16400, 21504, 13972, 16160, 17376, 15190, 14705, 21024, 14950, 15680, 20784, 15925, 15440, 16170, 16900, 15200, 24192, 17875, 17876, 16419, 16420, 14720, 16422, 14722, 18368, 23472, 20800, 16184, 17400, 15700, 14000, 17160, 16432, 15704, 20808, 16435, 17408, 18624, 14980, 13280, 16926, 15712, 14984, 26406, 18145, 18146, 18147, 18148, 16448, 18150, 18151, 18152, 21312, 16210, 16454, 18156, 14755, 18158, 20832, 18160, 15974, 19620, 17920, 16220, 18165, 14764, 16952, 18168, 17440, 14768, 27648, 18172, 17930, 16473, 15988, 18176, 15990, 16720, 15992, 23040, 15022, 15752, 15996, 16240, 13568, 18186, 16000, 14300, 18432, 18433, 20864, 18435, 18436, 16250, 18438, 14308, 18440, 23544, 17713, 18200, 18444, 18688, 13829, 21120, 18448, 17720, 20880, 16021, 13106, 18696, 14080, 14081, 18456, 13840, 18944, 20160, 13843, 13844, 17004, 14089, 18464, 19680, 14092, 16280]
set_option maxRecDepth 24000 in
def tr30 : Array Nat := #[59049, 39367, 39368, 39369, 34996, 32810, 39372, 30625, 35000, 39375, 29170, 24068, 35004, 28444, 30632, 32820, 35008, 24803, 39384, 27721, 29180, 30639, 21892, 24653, 35016, 24325, 27706, 39393, 27244, 27307, 29190, 24230, 31136, 24880, 24820, 25550, 35028, 27010, 27740, 28470, 29200, 24584, 30660, 21522, 22400, 32850, 24832, 24582, 35040, 24592, 24350, 25080, 27762, 24075, 39420, 26785, 27272, 27759, 24577, 25088, 29220, 24726, 25892, 30720, 31168, 24608, 24852, 24605, 22055, 25584, 24578, 21906, 35064, 23677, 27776, 24690, 24650, 26027, 27819, 26080, 25947, 39447, 27649, 27649, 29128, 27650, 24580, 28032, 22687, 27651, 31680, 23042, 24880, 27652, 27734, 23180, 31200, 27654, 23912, 28044, 24643, 24577, 30720, 24578, 25376, 27656, 24690, 27819, 35100, 26596, 26840, 27084, 27328, 27659, 27816, 24582, 24416, 29520, 24584, 24662, 29280, 23126, 21912, 25259, 24342, 24747, 30744, 24728, 31232, 27664, 23944, 24587, 32768, 27990, 23211, 32940, 24193, 26624, 27840, 24196, 23051, 31488, 24928, 24267, 35136, 27670, 23701, 24592, 24026, 24206, 26880, 24918, 24675, 32768, 23725, 21578, 27990, 24700, 24804, 28160, 25974, 24704, 41472, 26650, 26623, 26895, 26896, 25925, 27384, 24195, 25928, 36864, 25930, 24678, 25932, 24586, 24197, 27680, 25936, 22049, 32256, 21891, 25940, 24928, 22742, 23147, 25944, 21609, 24596, 35424, 29128, 27650, 31296, 27652, 25952, 27654, 22066, 27656, 28416, 24256, 23042, 27660, 27904, 25259, 24206, 27664, 32768, 27666, 24628, 27691, 25968, 23325, 22568, 27672, 24615, 28160, 35208, 23644, 24211, 24276, 23785, 27680, 27776, 21922, 24218, 28672, 25984, 25487, 28416, 22301, 23072, 26240, 24274, 24776, 28160, 23112, 24050, 28672, 23894, 26240, 26000, 28672, 26000]
set_option maxRecDepth 24000 in
def tr31 : Array Nat := #[78732, 59050, 52490, 59052, 52492, 43745, 52494, 45934, 52496, 59058, 43750, 32087, 52500, 41558, 40838, 43755, 46672, 37196, 52506, 41572, 43760, 45948, 32971, 33800, 52512, 36475, 41643, 59076, 40852, 36865, 43770, 38838, 46688, 36866, 33082, 36867, 52524, 36001, 36974, 41728, 38920, 29930, 43691, 36870, 32120, 46944, 37320, 41600, 46704, 35770, 36500, 37230, 37960, 37035, 52542, 40150, 40880, 41610, 34564, 36875, 43800, 32867, 36512, 45990, 46720, 34703, 49152, 34816, 33116, 37248, 34576, 30723, 52560, 35551, 36038, 36880, 37012, 34596, 41984, 37206, 38960, 59130, 39934, 36865, 40908, 36866, 34592, 36865, 36295, 36866, 47232, 36886, 34112, 38838, 36894, 43691, 46752, 36867, 31785, 42624, 32839, 32774, 36309, 32908, 36942, 37376, 32425, 36922, 52596, 36316, 35677, 41664, 36326, 36868, 37050, 31948, 36410, 42240, 34624, 35840, 39000, 32440, 32900, 36896, 32307, 33174, 43691, 33904, 41515, 36870, 31720, 37547, 33174, 36979, 34640, 55296, 40960, 36344, 37320, 35860, 34160, 41600, 32934, 32282, 46800, 36872, 35624, 35868, 36112, 33440, 37547, 31984, 37088, 46080, 34632, 36907, 38064, 32858, 32939, 37035, 39040, 32770, 55296, 41473, 41474, 41475, 41476, 34562, 41478, 32771, 41480, 41724, 36865, 36866, 41484, 41728, 32258, 36875, 41488, 36872, 43920, 32920, 34688, 37888, 37120, 37092, 41496, 36880, 41984, 47088, 35425, 35426, 46848, 36400, 41504, 36888, 32790, 37376, 49152, 32366, 32467, 42240, 34574, 36896, 33440, 36438, 32904, 41760, 37016, 36879, 41520, 31801, 32288, 37392, 34720, 32067, 52704, 35695, 35389, 38230, 35714, 32555, 36907, 37888, 36363, 40320, 41536, 34987, 37164, 32779, 30848, 34667, 33280, 32883, 43008, 38230, 33451, 39360, 32800, 34667, 43008, 32560, 34587]
set_option maxRecDepth 24000 in
def tr32 : Array Nat := #[118098, 78733, 78734, 78735, 78736, 65615, 78738, 61243, 69992, 78741, 65620, 49456, 78744, 62464, 61250, 65625, 70000, 49589, 78750, 55423, 58340, 65536, 48136, 55980, 70008, 54700, 56888, 78759, 61264, 48386, 65640, 53248, 70016, 55680, 49606, 51065, 78768, 53983, 55442, 62976, 58360, 49856, 61278, 48534, 43784, 70272, 49306, 55340, 70032, 47677, 48650, 49623, 55412, 48052, 78786, 53515, 54488, 55461, 54614, 49836, 58380, 49350, 48460, 65536, 62272, 47450, 49760, 49153, 49640, 55980, 51100, 49400, 70056, 53290, 54020, 56320, 55480, 51948, 56940, 49408, 58400, 82944, 59860, 53300, 61320, 53246, 51845, 53790, 48387, 53792, 65700, 51850, 49664, 54768, 49164, 48390, 70080, 51856, 49184, 73728, 48700, 51860, 50160, 49356, 55524, 51864, 48150, 49172, 78840, 53083, 53570, 55360, 54544, 51872, 55518, 44098, 49154, 64512, 50176, 43782, 58440, 51880, 49452, 49856, 51784, 45484, 61440, 46294, 62336, 51888, 49216, 43218, 49704, 49192, 49210, 70848, 55297, 58256, 55299, 55300, 49156, 62592, 43812, 55304, 70128, 51904, 47354, 55308, 55552, 44132, 49380, 55312, 49300, 56832, 52054, 48512, 55638, 46084, 52160, 55320, 51894, 55808, 78894, 55297, 55298, 55297, 55298, 55328, 58256, 65536, 55300, 55575, 49160, 49256, 56064, 55382, 45374, 51936, 55302, 46650, 63360, 49267, 46084, 55344, 49760, 49230, 55304, 56320, 55468, 70416, 47575, 47288, 62400, 48422, 55308, 48552, 47824, 47570, 56088, 55360, 49286, 55552, 49154, 43844, 61440, 48436, 49156, 57344, 50752, 51968, 55312, 50974, 49380, 56832, 55638, 44602, 70200, 52948, 53192, 53436, 53680, 48548, 54168, 49552, 54656, 56320, 55318, 46224, 55632, 48100, 49164, 57344, 48832, 47788, 59040, 52480, 49168, 52000, 49324, 57344, 58560, 52000, 46252]
def table : PeriodicMasked.T := #[tr0, tr1, tr2, tr3, tr4, tr5, tr6, tr7, tr8, tr9, tr10, tr11, tr12, tr13, tr14, tr15, tr16, tr17, tr18, tr19, tr20, tr21, tr22, tr23, tr24, tr25, tr26, tr27, tr28, tr29, tr30, tr31, tr32]
set_option maxRecDepth 24000 in
def reps : Array (Nat×Nat) := #[(0,0), (0,0), (0,1), (1,0), (0,2), (0,23), (1,1), (0,70), (0,3), (2,0), (0,24), (0,121), (1,2), (0,8), (0,71), (1,23), (0,4), (0,33), (2,1), (0,156), (0,25), (1,16), (0,122), (0,65), (1,3), (0,46), (0,9), (3,0), (0,72), (0,37), (1,24), (0,20), (0,5), (1,13), (0,34), (0,93), (2,2), (0,96), (0,157), (1,8), (0,26), (0,53), (1,17), (0,130), (0,123), (2,5), (0,66), (0,61), (1,4), (0,140), (0,47), (1,33), (0,10), (0,99), (3,1), (0,144), (0,73), (1,48), (0,38), (0,149), (1,25), (0,160), (0,21), (2,16), (0,6), (0,31), (1,14), (0,44), (0,35), (1,11), (0,94), (0,51), (2,3), (0,138), (0,97), (1,46), (0,158), (0,29), (1,9), (0,136), (0,27), (4,0), (0,54), (0,109), (1,18), (0,56), (0,131), (1,37), (0,124), (0,111), (2,6), (0,78), (0,67), (1,20), (0,62), (0,17), (1,5), (0,58), (0,141), (2,13), (0,48), (0,133), (1,34), (0,14), (0,11), (1,39), (0,100), (0,117), (3,2), (0,126), (0,145), (1,42), (0,74), (0,113), (1,49), (0,88), (0,39), (2,8), (0,150), (0,103), (1,26), (0,80), (0,161), (1,53), (0,22), (0,69), (2,17), (0,120), (0,7), (1,22), (0,32), (0,155), (1,15), (0,64), (0,45), (3,5), (0,36), (0,19), (1,12), (0,92), (0,95), (1,7), (0,52), (0,129), (2,4), (0,60), (0,139), (1,32), (0,98), (0,143), (1,47), (0,148), (0,159), (2,15), (0,30), (0,43), (1,10), (0,50), (0,137), (1,45), (0,28), (0,135), (4,1), (0,108), (0,55), (1,36), (0,110), (0,77), (1,19), (0,16), (0,57), (2,12), (0,132), (0,13), (1,38), (0,116), (0,125), (1,41), (0,112), (0,87), (2,7), (0,102), (0,79), (1,52), (0,68), (0,119), (1,21), (0,154), (0,63), (3,4), (0,18), (0,91), (1,6), (0,128), (0,59), (1,31), (0,142), (0,147), (2,14), (0,42), (0,49), (1,44), (0,134), (0,107), (1,35), (0,76), (0,15), (2,11), (0,12), (0,115), (1,40), (0,86), (0,101), (1,51), (0,118), (0,153), (3,3), (0,90), (0,127), (1,30), (0,146), (0,41), (1,43), (0,106), (0,75), (2,10), (0,114), (0,85), (1,50), (0,152), (0,89), (1,29), (0,40), (0,105), (2,9), (0,84), (0,151), (1,28), (0,104), (0,83), (1,27), (0,82), (0,81)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
lemma rep_checked : ∀ r : Fin 243, r.val≠0 →
    let z := reps[r.val]?.getD (0,0)
    z.1<5 ∧ z.2<groupLen 5 z.1 ∧ residue 5 z.1 z.2=r.val := by decide +kernel
lemma covers : Covers 5 := by
  intro r hr hn
  have hh := rep_checked ⟨r,hr⟩ hn
  exact ⟨_,hh.1,_,hh.2.1,hh.2.2⟩
lemma periods : Periods 5 := by
  intro v hv
  have h : ∀ i : Fin 5, 2^(groupLen 5 i.val)%3^(5-i.val)=1 := by decide +kernel
  exact h ⟨v,hv⟩
set_option maxRecDepth 24000 in
lemma table_size : ∀ i : Fin 33, (table[i.val]?.getD #[]).size=243 := by decide +kernel
lemma idx_lt (k : ℕ) : idx 30 k < 33 := by unfold idx; split <;> omega

def row (k : ℕ) : List ℕ :=
  (table[idx 30 k]?.getD #[]).toList.map (fun x => 3^((k-30)/3)*x)
lemma row_len (k : ℕ) : (row k).length=243 := by
  simp only [row,List.length_map,Array.length_toList]
  exact table_size ⟨idx 30 k,idx_lt k⟩
lemma row_get (k r : ℕ) (hr : r<243) : (row k)[r]'(by rwa [row_len]) = U 30 table k r := by
  simp only [row,List.getElem_map,Array.getElem_toList,U]
  have hidx : r < (table[idx 30 k]?.getD #[]).size := by rw [table_size ⟨idx 30 k,idx_lt k⟩]; exact hr
  have hh := Array.getElem?_eq_getElem hidx
  rw [hh,Option.getD_some]

def maskedRow (a b : ℕ) : List ℕ :=
  if 33≤a+b ∧ 3≤a then
    (row a).zipWith (fun x y => if x≤3*y then 0 else x) (row (a-3))
  else row a
lemma masked_len (a b : ℕ) : (maskedRow a b).length=243 := by
  unfold maskedRow
  split <;> simp [row_len]
lemma masked_get (a b r : ℕ) (hr : r<243) (hd : ¬dominated 30 table a b r) :
    (maskedRow a b)[r]'(by rwa [masked_len]) = U 30 table a r := by
  unfold maskedRow
  split
  · rename_i h
    rw [List.getElem_zipWith]
    rw [row_get a r hr,row_get (a-3) r hr]
    have hn : ¬ U 30 table a r≤3*U 30 table (a-3) r := fun H => hd ⟨h.1,h.2,H⟩
    rw [if_neg hn]
  · exact row_get a r hr

def checkCosts (a b : ℕ) : Bool :=
  let A:=maskedRow a b
  let B:=maskedRow b a
  let C:=row (a+b)
  addCheck 40 A B C && groupCheck 40 5 A B C

def checkA (a : ℕ) : Bool := (List.range 33).all fun b => if a≤b then checkCosts a b else true

lemma checkCosts_sound {a b r s : ℕ} (hc : checkCosts a b = true)
  (hr : r<243) (hs : s<243) (h₁ : 0<U 30 table a r) (h₂ : 0<U 30 table b s)
  (hd₁ : ¬dominated 30 table a b r) (hd₂ : ¬dominated 30 table b a s) :
  U 30 table a r+U 30 table b s≤U 30 table (a+b) ((r+s)%243) ∧
  U 30 table a r*U 30 table b s≤U 30 table (a+b) ((r*s)%243) := by
  simp only [checkCosts,Bool.and_eq_true] at hc
  let A:=maskedRow a b
  let B:=maskedRow b a
  let C:=row (a+b)
  have hA : r<A.length := by dsimp [A]; rwa [masked_len]
  have hB : s<B.length := by dsimp [B]; rwa [masked_len]
  have hC : 0<C.length := by dsimp [C]; rw [row_len]; decide
  have hAr : A[r]=U 30 table a r := masked_get a b r hr hd₁
  have hBs : B[s]=U 30 table b s := masked_get b a s hs hd₂
  have ha := addCheck_sound hc.1 hA hB hC (by rw [hAr]; exact h₁) (by rw [hBs]; exact h₂)
  have hm := groupCheck_sound covers periods hc.2 hA hB hC
  have hLen : C.length=243 := row_len (a+b)
  have hCa : C[(r+s)%C.length]'(Nat.mod_lt _ hC)=U 30 table (a+b) ((r+s)%243) := by
    have hh := row_get (a+b) ((r+s)%243) (by omega)
    refine Eq.trans ?_ hh
    congr 1
    rw [hLen]
  have hCm : C[(r*s)%C.length]'(Nat.mod_lt _ hC)=U 30 table (a+b) ((r*s)%243) := by
    have hh := row_get (a+b) ((r*s)%243) (by omega)
    refine Eq.trans ?_ hh
    congr 1
    rw [hLen]
  change A[r]+B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) at ha
  change A[r]*B[s]≤C[(r*s)%C.length]'(Nat.mod_lt _ hC) at hm
  rw [hAr,hBs,hCa] at ha
  rw [hAr,hBs,hCm] at hm
  exact ⟨ha,hm⟩


def v0 : PackedVec.Vec 40 := PackedVec.make 40 [9565938, 6377373, 6377454, 6377535, 6377616, 5314815, 6377778, 4960683, 5669352, 6378021, 5315220, 4005936, 6378264, 5059584, 4961250, 5315625, 5670000, 4016709, 6378750, 4489263, 4725540, 5308416, 3899016, 4534380, 5670648, 4430700, 4607928, 6379479, 4962384, 3919266, 5316840, 4313088, 5671296, 4510080, 4018086, 4136265, 6380208, 4372623, 4490802, 5101056, 4727160, 4038336, 4963518, 3931254, 3546504, 5692032, 3993786, 4482540, 5672592, 3861837, 3940650, 4019463, 4488372, 3892212, 6381666, 4334715, 4413528, 4492341, 4423734, 4036716, 4728780, 3997350, 3925260, 5308416, 5044032, 3843450, 4030560, 3981393, 4020840, 4534380, 4139100, 4001400, 5674536, 4316490, 4375620, 4561920, 4493880, 4207788, 4612140, 4002048, 4730400, 6718464, 4848660, 4317300, 4966920, 4312926, 4199445, 4356990, 3919347, 4357152, 5321700, 4199850, 4022784, 4436208, 3982284, 3919590, 5676480, 4200336, 3983904, 5971968, 3944700, 4200660, 4062960, 3997836, 4497444, 4200984, 3900150, 3982932, 6386040, 4299723, 4339170, 4484160, 4418064, 4201632, 4496958, 3571938, 3981474, 5225472, 4064256, 3546342, 4733640, 4202280, 4005612, 4038336, 4194504, 3684204, 4976640, 3749814, 5049216, 4202928, 3986496, 3500658, 4026024, 3984552, 3986010, 5738688, 4479057, 4718736, 4479219, 4479300, 3981636, 5069952, 3548772, 4479624, 5680368, 4204224, 3835674, 4479948, 4499712, 3574692, 3999780, 4480272, 3993300, 4603392, 4216374, 3929472, 4506678, 3732804, 4224960, 4480920, 4203414, 4520448, 6390414, 4479057, 4479138, 4479057, 4479138, 4481568, 4718736, 5308416, 4479300, 4501575, 3981960, 3989736, 4541184, 4485942, 3675294, 4206816, 4479462, 3778650, 5132160, 3990627, 3732804, 4482864, 4030560, 3987630, 4479624, 4561920, 4492908, 5703696, 3853575, 3830328, 5054400, 3922182, 4479948, 3932712, 3873744, 3853170, 4543128, 4484160, 3992166, 4499712, 3981474, 3551364, 4976640, 3923316, 3981636, 4644864, 4110912, 4209408, 4480272, 4128894, 3999780, 4603392, 4506678, 3612762, 5686200, 4288788, 4308552, 4328316, 4348080, 3932388, 4387608, 4013712, 4427136, 4561920, 4480758, 3744144, 4506192, 3896100, 3982284, 4644864, 3955392, 3870828, 4782240, 4250880, 3982608, 4212000, 3995244, 4644864, 4743360, 4212000, 3746412]
def v1 : PackedVec.Vec 40 := PackedVec.make 40 [6377373, 6377454, 6377616, 5669352, 5670000, 5671296, 5044032, 5049216, 5059584, 4607928, 4488372, 4497444, 4110912, 3989736, 3997836, 3981636, 5308416, 3919590, 3853575, 4718736, 4313088, 3925260, 4194504, 5314815, 5315220, 4725540, 4727160, 4730400, 4203414, 4207788, 4216374, 3843450, 3986496, 4016709, 4018086, 4020840, 4479057, 3919266, 4423734, 3981474, 3955392, 3932388, 4484160, 3929472, 3981393, 3986010, 4430700, 3940650, 3944700, 3992166, 3732804, 4001400, 3548772, 4038336, 4848660, 4479138, 4312926, 4479300, 4200336, 4479948, 4204224, 4482540, 3982284, 4492908, 3984552, 4534380, 3993786, 4022784, 4030560, 3684204, 4960683, 4961250, 4962384, 4413528, 4418064, 4427136, 3923316, 4481568, 4199850, 3732804, 4202280, 3746412, 4212000, 4644864, 4250880, 3744144, 4128894, 3778650, 3571938, 3982284, 4288788, 3830328, 4479300, 4136265, 4139100, 3981636, 4372623, 4375620, 4499712, 3892212, 3900150, 3999780, 3990627, 3546342, 3995244, 3870828, 4013712, 3551364, 4479057, 4317300, 4479138, 4357152, 4479462, 4201632, 4480758, 4209408, 4485942, 3982932, 4506678, 3987630, 3749814, 4005936, 3899016, 3546504, 3919347, 3675294, 4299723, 4308552, 3922182, 4479624, 3931254, 4199445, 3981960, 4200660, 3981474, 4520448, 4002048, 4224960, 4316490, 3835674, 3861837, 3983904, 3873744, 3574692, 4334715, 4339170, 4348080, 3853170, 4480272, 4036716, 4064256, 3982608, 3896100, 3612762, 4561920, 3500658, 4489263, 4490802, 4493880, 3993300, 3997350, 4005612]
def v2 : PackedVec.Vec 40 := PackedVec.make 40 [6377535, 6377778, 6378264, 5670648, 5672592, 5676480, 5054400, 5069952, 5101056, 4612140, 4506678, 4534380, 4479219, 4510080, 4030560, 4026024, 5308416, 4963518, 4966920, 4718736, 4436208, 4479624, 4202928, 5315625, 5316840, 4728780, 4733640, 4743360, 4212000, 4644864, 4328316, 3932712, 4479948, 4019463, 4062960, 4976640, 4479057, 4356990, 4541184, 4200984, 4480272, 4206816, 4484160, 4387608, 4499712, 4480920, 4561920, 3999780, 4492341, 4496958, 4506192, 4603392, 4482864, 4038336]
def v3 : PackedVec.Vec 40 := PackedVec.make 40 [6378021, 6378750, 6380208, 5674536, 5680368, 5692032, 5321700, 5132160, 5225472, 4782240, 4561920, 4644864, 4501575, 5971968, 4543128, 4603392, 5308416, 4976640]
def v4 : PackedVec.Vec 40 := PackedVec.make 40 [6379479, 6381666, 6386040, 5686200, 5703696, 5738688]
def v5 : PackedVec.Vec 40 := PackedVec.make 40 [6718464, 6390414]
def v6 : PackedVec.Vec 40 := PackedVec.make 40 [14348907, 9566181, 9566424, 9566667, 8504028, 7972830, 9567396, 7441875, 8505000, 9568125, 7088310, 5848524, 8505972, 6911892, 7443576, 7975260, 8506944, 6027129, 9570312, 6736203, 7090740, 7445277, 5319756, 5990679, 8508888, 5910975, 6732558, 9572499, 6620292, 6635601, 7093170, 5887890, 7566048, 6045840, 6031260, 6208650, 8511804, 6563430, 6740820, 6918210, 7095600, 5973912, 7450380, 5229846, 5443200, 7982550, 6034176, 5973426, 8514720, 5975856, 5917050, 6094440, 6746166, 5850225, 9579060, 6508755, 6627096, 6745437, 5972211, 6096384, 7100460, 6008418, 6291756, 7464960, 7573824, 5979744, 6039036, 5979015, 5359365, 6216912, 5972454, 5323158, 8520552, 5753511, 6749568, 5999670, 5989950, 6324561, 6760017, 6337440, 6305121, 9585621, 6718707, 6718707, 7078104, 6718950, 5972940, 6811776, 5512941, 6719193, 7698240, 5599206, 6045840, 6719436, 6739362, 5632740, 7581600, 6719922, 5810616, 6814692, 5988249, 5972211, 7464960, 5972454, 6166368, 6720408, 5999670, 6760017, 8529300, 6462828, 6522120, 6581412, 6640704, 6721137, 6759288, 5973426, 5933088, 7173360, 5973912, 5992866, 7115040, 5619618, 5324616, 6137937, 5915106, 6013521, 7470792, 6008904, 7589376, 6722352, 5818392, 5974641, 7962624, 6801570, 5640273, 8004420, 5878899, 6469632, 6765120, 5879628, 5601393, 7651584, 6057504, 5896881, 8538048, 6723810, 5759343, 5975856, 5838318, 5882058, 6531840, 6055074, 5996025, 7962624, 5765175, 5243454, 6801570, 6002100, 6027372, 6842880, 6311682, 6003072, 10077696, 6475950, 6469389, 6535485, 6535728, 6299775, 6654312, 5879385, 6300504, 8957952, 6300990, 5996754, 6301476, 5974398, 5879871, 6726240, 6302448, 5357907, 7838208, 5319513, 6303420, 6057504, 5526306, 5624721, 6304392, 5250987, 5976828, 8608032, 7078104, 6718950, 7604928, 6719436, 6306336, 6719922, 5362038, 6720408, 6905088, 5894208, 5599206, 6721380, 6780672, 6137937, 5882058, 6722352, 7962624, 6722838, 5984604, 6728913, 6310224, 5667975, 5484024, 6724296, 5981445, 6842880, 8555544, 5745492, 5883273, 5899068, 5779755, 6726240, 6749568, 5327046, 5884974, 6967296, 6314112, 6193341, 6905088, 5419143, 5606496, 6376320, 5898582, 6020568, 6842880, 5616216, 5844150, 6967296, 5806242, 6376320, 6318000, 6967296, 6318000]
def v7 : PackedVec.Vec 40 := PackedVec.make 40 [9566181, 9566424, 8504028, 8505000, 8506944, 7566048, 7573824, 7589376, 6911892, 6732558, 6746166, 6166368, 5984604, 5996754, 5972454, 7962624, 5879385, 5632740, 7078104, 6469632, 5887890, 6291756, 5915106, 7972830, 7088310, 7090740, 7095600, 6305121, 6311682, 6324561, 5765175, 5979744, 5818392, 6027129, 6031260, 5359365, 5878899, 6635601, 5972211, 5933088, 5898582, 6726240, 5894208, 5243454, 5979015, 5640273, 5910975, 5917050, 5988249, 5599206, 6002100, 5323158, 6057504, 5973912, 6718707, 6469389, 6718950, 6300504, 6719922, 6306336, 6723810, 5973426, 6739362, 5976828, 6801570, 5990679, 6034176, 6045840, 5526306, 6013521, 7441875, 7443576, 6620292, 6627096, 6640704, 5884974, 6722352, 6299775, 5599206, 6303420, 5619618, 6318000, 6967296, 6376320, 5616216, 6193341, 5667975, 5357907, 5973426, 5606496, 5745492, 6718950, 5879628, 6208650, 5972454, 5601393, 6563430, 6749568, 5838318, 5850225, 5999670, 5484024, 5319513, 5992866, 5806242, 6020568, 5327046, 6137937, 6475950, 6718707, 6535728, 6719193, 6302448, 6721137, 6314112, 6728913, 5974398, 6760017, 5981445, 5624721, 6008904, 5848524, 5319756, 5443200, 5512941, 5879871, 6462828, 5883273, 6719436, 5896881, 5229846, 5972940, 6300990, 5972211, 6780672, 6003072, 6337440, 6027372, 5753511, 5759343, 5975856, 5810616, 5362038, 5882058, 6508755, 6522120, 5779755, 6720408, 6055074, 6096384, 5973912, 5844150, 5419143, 6842880, 5250987, 5974641, 6736203, 6740820, 5989950, 5996025, 6008418, 5324616]
def v8 : PackedVec.Vec 40 := PackedVec.make 40 [9566667, 9567396, 8505972, 8508888, 8514720, 7581600, 7604928, 7651584, 6918210, 6760017, 6801570, 6216912, 6765120, 6045840, 6039036, 7962624, 7445277, 7450380, 7078104, 6654312, 6719436, 6304392, 6722352, 7975260, 7093170, 7100460, 7115040, 6318000, 6967296, 6376320, 5899068, 6719922, 5975856, 6094440, 7464960, 5882058, 6535485, 6811776, 6301476, 6720408, 6310224, 6726240, 6581412, 6749568, 6721380, 6842880, 5999670, 6531840, 6745437, 6759288, 6905088, 6724296, 6057504, 6137937]
def v9 : PackedVec.Vec 40 := PackedVec.make 40 [9568125, 9570312, 8511804, 8520552, 8538048, 7982550, 7698240, 7838208, 7173360, 6842880, 6967296, 6722838, 8957952, 6814692, 6905088, 7962624, 7464960, 7470792]
def v10 : PackedVec.Vec 40 := PackedVec.make 40 [9572499, 9579060, 8529300, 8555544, 8608032, 8004420]
def v11 : PackedVec.Vec 40 := PackedVec.make 40 [9585621, 10077696]
def v12 : PackedVec.Vec 40 := PackedVec.make 40 [19131876, 14349150, 12755070, 14349636, 12755556, 10630035, 12756042, 11161962, 12756528, 14351094, 10631250, 7797141, 12757500, 10098594, 9923634, 10632465, 11341296, 9038628, 12758958, 10101996, 10633680, 11165364, 8011953, 8213400, 12760416, 8863425, 10119249, 14355468, 9927036, 8958195, 10636110, 9437634, 11345184, 8958438, 8038926, 8958681, 12763332, 8748243, 8984682, 10139904, 9457560, 7272990, 10616913, 8959410, 7805160, 11407392, 9068760, 10108800, 11349072, 8692110, 8869500, 9046890, 9224280, 8999505, 12767706, 9756450, 9933840, 10111230, 8399052, 8960625, 10643400, 7986681, 8872416, 11175570, 11352960, 8432829, 11943936, 8460288, 8047188, 9051264, 8401968, 7465689, 12772080, 8638893, 8757234, 8961840, 8993916, 8406828, 10202112, 9041058, 9467280, 14368590, 9703962, 8958195, 9940644, 8958438, 8405856, 8958195, 8819685, 8958438, 11477376, 8963298, 8289216, 9437634, 8965242, 10616913, 11360736, 8958681, 7723755, 10357632, 7979877, 7964082, 8823087, 7996644, 8976906, 9082368, 7879275, 8972046, 12780828, 8824788, 8669511, 10124352, 8827218, 8958924, 9003150, 7763364, 8847630, 10264320, 8413632, 8709120, 9477000, 7882920, 7994700, 8965728, 7850601, 8061282, 10616913, 8238672, 10088145, 8959410, 7707960, 9123921, 8061282, 8985897, 8417520, 13436928, 9953280, 8831592, 9068760, 8713980, 8300880, 10108800, 8002962, 7844526, 11372400, 8959896, 8656632, 8715924, 8775216, 8125920, 9123921, 7772112, 9012384, 11197440, 8415576, 8968401, 9249552, 7984494, 8004177, 8999505, 9486720, 7963110, 13436928, 10077939, 10078182, 10078425, 10078668, 8398566, 10079154, 7963353, 10079640, 10138932, 8958195, 8958438, 10080612, 10139904, 7838694, 8960625, 10081584, 8959896, 10672560, 7999560, 8429184, 9206784, 9020160, 9013356, 10083528, 8961840, 10202112, 11442384, 8608275, 8608518, 11384064, 8845200, 10085472, 8963784, 7967970, 9082368, 11943936, 7864938, 7889481, 10264320, 8401482, 8965728, 8125920, 8854434, 7995672, 10147680, 8994888, 8961597, 10089360, 7727643, 7845984, 9086256, 8436960, 7792281, 12807072, 8673885, 8599527, 9289890, 8678502, 7910865, 8968401, 9206784, 8836209, 9797760, 10093248, 8501841, 9030852, 7965297, 7496064, 8424081, 8087040, 7990569, 10450944, 9289890, 8128593, 9564480, 7970400, 8424081, 10450944, 7912080, 8404641]
def v13 : PackedVec.Vec 40 := PackedVec.make 40 [14349150, 12755070, 12755556, 12756528, 11341296, 11345184, 11352960, 10088145, 10098594, 10119249, 9224280, 8976906, 8994888, 8958438, 7996644, 7995672, 7963353, 10616913, 8608275, 8831592, 9437634, 8872416, 7850601, 10630035, 10631250, 10633680, 9457560, 9467280, 9486720, 8406828, 8415576, 8432829, 7707960, 9038628, 8038926, 8047188, 9953280, 8958195, 8399052, 8847630, 8087040, 7910865, 7864938, 8968401, 8460288, 8417520, 8863425, 8869500, 7979877, 7889481, 7984494, 7465689, 8002962, 7272990, 9703962, 10078182, 8958438, 10079640, 8958681, 10085472, 8959896, 10108800, 8965242, 10202112, 8985897, 8213400, 9068760, 8289216, 9020160, 8061282, 11161962, 9923634, 9927036, 9933840, 8827218, 8836209, 8854434, 8398566, 8963298, 8429184, 7882920, 8404641, 7912080, 8424081, 9289890, 8501841, 7727643, 8959896, 7763364, 7496064, 8673885, 8608518, 8713980, 8958681, 8401968, 8300880, 8748243, 8757234, 8775216, 8999505, 7879275, 7845984, 7999560, 8709120, 7970400, 7990569, 9206784, 8965728, 10077939, 8958195, 10078668, 8958438, 10081584, 8958924, 10093248, 8961597, 10139904, 8972046, 8436960, 9013356, 8238672, 7797141, 8011953, 7805160, 8819685, 7838694, 8824788, 8599527, 8845200, 7844526, 8959410, 8405856, 8958195, 7964082, 8401482, 7963110, 9041058, 8004177, 8638893, 8656632, 8692110, 7723755, 7967970, 8125920, 9756450, 8669511, 8678502, 9082368, 7772112, 8960625, 8413632, 8128593, 7965297, 7792281, 8961840, 9123921, 10101996, 8984682, 8993916, 9012384, 7986681, 7994700]
def v14 : PackedVec.Vec 40 := PackedVec.make 40 [14349636, 12756042, 12757500, 12760416, 11349072, 11360736, 11384064, 10108800, 10139904, 10202112, 9249552, 9051264, 9068760, 8958438, 11943936, 8061282, 11165364, 10616913, 9940644, 10079154, 9437634, 10083528, 8959410, 10632465, 10636110, 10643400, 9477000, 10450944, 9564480, 8424081, 9289890, 8963784, 8715924, 9046890, 8823087, 8125920, 10078425, 8958195, 10080612, 9082368, 10089360, 8960625, 10124352, 8968401, 10264320, 8999505, 8961840, 9123921, 10111230, 9003150, 9030852, 9086256, 9206784, 8965728]
def v15 : PackedVec.Vec 40 := PackedVec.make 40 [14351094, 12758958, 12763332, 12772080, 11372400, 11407392, 11477376, 10672560, 10264320, 10450944, 9797760, 10147680, 10138932, 10357632, 11943936, 11197440, 11175570, 10616913]
def v16 : PackedVec.Vec 40 := PackedVec.make 40 [14355468, 12767706, 12780828, 12807072, 11442384, 13436928]
def v17 : PackedVec.Vec 40 := PackedVec.make 40 [14368590, 13436928]
def v18 : PackedVec.Vec 40 := PackedVec.make 40 (v0.vals.map fun x => 3*x)
def v19 : PackedVec.Vec 40 := PackedVec.make 40 (v1.vals.map fun x => 3*x)
def v20 : PackedVec.Vec 40 := PackedVec.make 40 (v2.vals.map fun x => 3*x)
def v21 : PackedVec.Vec 40 := PackedVec.make 40 (v3.vals.map fun x => 3*x)
def v22 : PackedVec.Vec 40 := PackedVec.make 40 (v4.vals.map fun x => 3*x)
def v23 : PackedVec.Vec 40 := PackedVec.make 40 (v5.vals.map fun x => 3*x)
def v24 : PackedVec.Vec 40 := PackedVec.make 40 (v6.vals.map fun x => 3*x)
def v25 : PackedVec.Vec 40 := PackedVec.make 40 (v7.vals.map fun x => 3*x)
def v26 : PackedVec.Vec 40 := PackedVec.make 40 (v8.vals.map fun x => 3*x)
def v27 : PackedVec.Vec 40 := PackedVec.make 40 (v9.vals.map fun x => 3*x)
def v28 : PackedVec.Vec 40 := PackedVec.make 40 (v10.vals.map fun x => 3*x)
def v29 : PackedVec.Vec 40 := PackedVec.make 40 (v11.vals.map fun x => 3*x)
def v30 : PackedVec.Vec 40 := PackedVec.make 40 (v12.vals.map fun x => 3*x)
def v31 : PackedVec.Vec 40 := PackedVec.make 40 (v13.vals.map fun x => 3*x)
def v32 : PackedVec.Vec 40 := PackedVec.make 40 (v14.vals.map fun x => 3*x)
def v33 : PackedVec.Vec 40 := PackedVec.make 40 (v15.vals.map fun x => 3*x)
def v34 : PackedVec.Vec 40 := PackedVec.make 40 (v16.vals.map fun x => 3*x)
def v35 : PackedVec.Vec 40 := PackedVec.make 40 (v17.vals.map fun x => 3*x)
def v36 : PackedVec.Vec 40 := PackedVec.make 40 (v0.vals.map fun x => 9*x)
def v37 : PackedVec.Vec 40 := PackedVec.make 40 (v1.vals.map fun x => 9*x)
def v38 : PackedVec.Vec 40 := PackedVec.make 40 (v2.vals.map fun x => 9*x)
def v39 : PackedVec.Vec 40 := PackedVec.make 40 (v3.vals.map fun x => 9*x)
def v40 : PackedVec.Vec 40 := PackedVec.make 40 (v4.vals.map fun x => 9*x)
def v41 : PackedVec.Vec 40 := PackedVec.make 40 (v5.vals.map fun x => 9*x)
def v42 : PackedVec.Vec 40 := PackedVec.make 40 (v6.vals.map fun x => 9*x)
def v43 : PackedVec.Vec 40 := PackedVec.make 40 (v7.vals.map fun x => 9*x)
def v44 : PackedVec.Vec 40 := PackedVec.make 40 (v8.vals.map fun x => 9*x)
def v45 : PackedVec.Vec 40 := PackedVec.make 40 (v9.vals.map fun x => 9*x)
def v46 : PackedVec.Vec 40 := PackedVec.make 40 (v10.vals.map fun x => 9*x)
def v47 : PackedVec.Vec 40 := PackedVec.make 40 (v11.vals.map fun x => 9*x)
def v48 : PackedVec.Vec 40 := PackedVec.make 40 (v12.vals.map fun x => 9*x)
def v49 : PackedVec.Vec 40 := PackedVec.make 40 (v13.vals.map fun x => 9*x)
def v50 : PackedVec.Vec 40 := PackedVec.make 40 (v14.vals.map fun x => 9*x)
def v51 : PackedVec.Vec 40 := PackedVec.make 40 (v15.vals.map fun x => 9*x)
def v52 : PackedVec.Vec 40 := PackedVec.make 40 (v16.vals.map fun x => 9*x)
def v53 : PackedVec.Vec 40 := PackedVec.make 40 (v17.vals.map fun x => 9*x)
def v54 : PackedVec.Vec 40 := PackedVec.make 40 (v0.vals.map fun x => 27*x)
def v55 : PackedVec.Vec 40 := PackedVec.make 40 (v1.vals.map fun x => 27*x)
def v56 : PackedVec.Vec 40 := PackedVec.make 40 (v2.vals.map fun x => 27*x)
def v57 : PackedVec.Vec 40 := PackedVec.make 40 (v3.vals.map fun x => 27*x)
def v58 : PackedVec.Vec 40 := PackedVec.make 40 (v4.vals.map fun x => 27*x)
def v59 : PackedVec.Vec 40 := PackedVec.make 40 (v5.vals.map fun x => 27*x)
def v60 : PackedVec.Vec 40 := PackedVec.make 40 (v6.vals.map fun x => 27*x)
def v61 : PackedVec.Vec 40 := PackedVec.make 40 (v7.vals.map fun x => 27*x)
def v62 : PackedVec.Vec 40 := PackedVec.make 40 (v8.vals.map fun x => 27*x)
def v63 : PackedVec.Vec 40 := PackedVec.make 40 (v9.vals.map fun x => 27*x)
def v64 : PackedVec.Vec 40 := PackedVec.make 40 (v10.vals.map fun x => 27*x)
def v65 : PackedVec.Vec 40 := PackedVec.make 40 (v11.vals.map fun x => 27*x)
def v66 : PackedVec.Vec 40 := PackedVec.make 40 (v12.vals.map fun x => 27*x)
def v67 : PackedVec.Vec 40 := PackedVec.make 40 (v13.vals.map fun x => 27*x)
def v68 : PackedVec.Vec 40 := PackedVec.make 40 (v14.vals.map fun x => 27*x)
def v69 : PackedVec.Vec 40 := PackedVec.make 40 (v15.vals.map fun x => 27*x)
def v70 : PackedVec.Vec 40 := PackedVec.make 40 (v16.vals.map fun x => 27*x)
def v71 : PackedVec.Vec 40 := PackedVec.make 40 (v17.vals.map fun x => 27*x)
def v72 : PackedVec.Vec 40 := PackedVec.make 40 (v0.vals.map fun x => 81*x)
def v73 : PackedVec.Vec 40 := PackedVec.make 40 (v1.vals.map fun x => 81*x)
def v74 : PackedVec.Vec 40 := PackedVec.make 40 (v2.vals.map fun x => 81*x)
def v75 : PackedVec.Vec 40 := PackedVec.make 40 (v3.vals.map fun x => 81*x)
def v76 : PackedVec.Vec 40 := PackedVec.make 40 (v4.vals.map fun x => 81*x)
def v77 : PackedVec.Vec 40 := PackedVec.make 40 (v5.vals.map fun x => 81*x)
def v78 : PackedVec.Vec 40 := PackedVec.make 40 (v6.vals.map fun x => 81*x)
def v79 : PackedVec.Vec 40 := PackedVec.make 40 (v7.vals.map fun x => 81*x)
def v80 : PackedVec.Vec 40 := PackedVec.make 40 (v8.vals.map fun x => 81*x)
def v81 : PackedVec.Vec 40 := PackedVec.make 40 (v9.vals.map fun x => 81*x)
def v82 : PackedVec.Vec 40 := PackedVec.make 40 (v10.vals.map fun x => 81*x)
def v83 : PackedVec.Vec 40 := PackedVec.make 40 (v11.vals.map fun x => 81*x)
def v84 : PackedVec.Vec 40 := PackedVec.make 40 (v12.vals.map fun x => 81*x)
def v85 : PackedVec.Vec 40 := PackedVec.make 40 (v13.vals.map fun x => 81*x)
def v86 : PackedVec.Vec 40 := PackedVec.make 40 (v14.vals.map fun x => 81*x)
def v87 : PackedVec.Vec 40 := PackedVec.make 40 (v15.vals.map fun x => 81*x)
def v88 : PackedVec.Vec 40 := PackedVec.make 40 (v16.vals.map fun x => 81*x)
def v89 : PackedVec.Vec 40 := PackedVec.make 40 (v17.vals.map fun x => 81*x)
def v90 : PackedVec.Vec 40 := PackedVec.make 40 (v0.vals.map fun x => 243*x)
def v91 : PackedVec.Vec 40 := PackedVec.make 40 (v1.vals.map fun x => 243*x)
def v92 : PackedVec.Vec 40 := PackedVec.make 40 (v2.vals.map fun x => 243*x)
def v93 : PackedVec.Vec 40 := PackedVec.make 40 (v3.vals.map fun x => 243*x)
def v94 : PackedVec.Vec 40 := PackedVec.make 40 (v4.vals.map fun x => 243*x)
def v95 : PackedVec.Vec 40 := PackedVec.make 40 (v5.vals.map fun x => 243*x)
def v96 : PackedVec.Vec 40 := PackedVec.make 40 (v6.vals.map fun x => 243*x)
def v97 : PackedVec.Vec 40 := PackedVec.make 40 (v7.vals.map fun x => 243*x)
def v98 : PackedVec.Vec 40 := PackedVec.make 40 (v8.vals.map fun x => 243*x)
def v99 : PackedVec.Vec 40 := PackedVec.make 40 (v9.vals.map fun x => 243*x)
def v100 : PackedVec.Vec 40 := PackedVec.make 40 (v10.vals.map fun x => 243*x)
def v101 : PackedVec.Vec 40 := PackedVec.make 40 (v11.vals.map fun x => 243*x)
def v102 : PackedVec.Vec 40 := PackedVec.make 40 (v12.vals.map fun x => 243*x)
def v103 : PackedVec.Vec 40 := PackedVec.make 40 (v13.vals.map fun x => 243*x)
def v104 : PackedVec.Vec 40 := PackedVec.make 40 (v14.vals.map fun x => 243*x)
def v105 : PackedVec.Vec 40 := PackedVec.make 40 (v15.vals.map fun x => 243*x)
def v106 : PackedVec.Vec 40 := PackedVec.make 40 (v16.vals.map fun x => 243*x)
def v107 : PackedVec.Vec 40 := PackedVec.make 40 (v17.vals.map fun x => 243*x)
def v108 : PackedVec.Vec 40 := PackedVec.make 40 (v0.vals.map fun x => 729*x)
def v109 : PackedVec.Vec 40 := PackedVec.make 40 (v1.vals.map fun x => 729*x)
def v110 : PackedVec.Vec 40 := PackedVec.make 40 (v2.vals.map fun x => 729*x)
def v111 : PackedVec.Vec 40 := PackedVec.make 40 (v3.vals.map fun x => 729*x)
def v112 : PackedVec.Vec 40 := PackedVec.make 40 (v4.vals.map fun x => 729*x)
def v113 : PackedVec.Vec 40 := PackedVec.make 40 (v5.vals.map fun x => 729*x)
def v114 : PackedVec.Vec 40 := PackedVec.make 40 (v6.vals.map fun x => 729*x)
def v115 : PackedVec.Vec 40 := PackedVec.make 40 (v7.vals.map fun x => 729*x)
def v116 : PackedVec.Vec 40 := PackedVec.make 40 (v8.vals.map fun x => 729*x)
def v117 : PackedVec.Vec 40 := PackedVec.make 40 (v9.vals.map fun x => 729*x)
def v118 : PackedVec.Vec 40 := PackedVec.make 40 (v10.vals.map fun x => 729*x)
def v119 : PackedVec.Vec 40 := PackedVec.make 40 (v11.vals.map fun x => 729*x)
def v120 : PackedVec.Vec 40 := PackedVec.make 40 (v12.vals.map fun x => 729*x)
def v121 : PackedVec.Vec 40 := PackedVec.make 40 (v13.vals.map fun x => 729*x)
def v122 : PackedVec.Vec 40 := PackedVec.make 40 (v14.vals.map fun x => 729*x)
def v123 : PackedVec.Vec 40 := PackedVec.make 40 (v15.vals.map fun x => 729*x)
def v124 : PackedVec.Vec 40 := PackedVec.make 40 (v16.vals.map fun x => 729*x)
def v125 : PackedVec.Vec 40 := PackedVec.make 40 (v17.vals.map fun x => 729*x)
def v126 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 1946, 0, 1948, 1220, 1950, 1708, 1952, 0, 0, 1226, 1956, 1228, 0, 1230, 1231, 1232, 1962, 0, 0, 1722, 0, 995, 1968, 0, 0, 0, 1729, 1730, 1731, 1732, 0, 1734, 0, 1736, 1980, 1252, 1010, 0, 1012, 1256, 0, 1744, 1016, 1746, 0, 1262, 1263, 1264, 1265, 1752, 1267, 1025, 1998, 0, 0, 0, 0, 1760, 0, 1519, 1520, 1764, 0, 1280, 0, 1282, 1526, 0, 1285, 1043, 2016, 1288, 0, 1776, 1048, 1292, 1536, 1537, 1538, 0, 0, 1298, 0, 1300, 1544, 1302, 0, 1304, 0, 1792, 0, 0, 0, 1310, 0, 1312, 0, 1800, 1558, 1316, 0, 1075, 2048, 1320, 0, 1322, 2052, 1324, 1568, 1326, 1084, 1328, 0, 1330, 1088, 2304, 1333, 1334, 1335, 1336, 0, 1824, 0, 0, 0, 0, 0, 1344, 1345, 1346, 1347, 1348, 0, 0, 1351, 1352, 0, 0, 1355, 1356, 1600, 1358, 0, 1360, 0, 0, 0, 0, 1365, 0, 0, 1368, 0, 1370, 1371, 1372, 0, 1374, 1375, 1376, 2592, 0, 0, 0, 0, 1625, 0, 0, 0, 0, 1630, 0, 0, 0, 1148, 1635, 0, 1394, 0, 0, 1640, 0, 0, 1400, 0, 0, 1160, 0, 1405, 1406, 1650, 1408, 0, 1410, 0, 0, 0, 0, 1172, 1416, 1417, 0, 0, 0, 1664, 1665, 0, 0, 1425, 1183, 0, 1428, 0, 1430, 2160, 0, 1190, 1920, 1192, 0, 1680, 952, 1196, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 0, 1448, 0, 1450, 1208, 1452, 0, 0, 1455, 1456, 0]
def v127 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1946, 1948, 1952, 1231, 0, 0, 0, 1228, 0, 1267, 2048, 0, 0, 1075, 1664, 0, 1310, 1405, 1352, 1732, 1520, 0, 1220, 0, 0, 1012, 1538, 1375, 1292, 0, 1280, 1345, 1232, 0, 1526, 1351, 1730, 0, 1088, 0, 0, 0, 1370, 1282, 0, 0, 1265, 1558, 1172, 1372, 1043, 1600, 1256, 0, 0, 1300, 0, 1312, 0, 1360, 1262, 0, 1160, 1348, 995, 0, 0, 0, 0, 1708, 0, 1729, 0, 1084, 1196, 0, 1625, 1792, 1640, 1336, 0, 1456, 0, 1450, 1442, 1183, 1394, 1330, 1445, 0, 1406, 0, 1736, 1285, 1355, 1252, 0, 0, 1025, 0, 0, 0, 1334, 0, 1448, 952, 0, 0, 1298, 0, 1304, 0, 1328, 1441, 0, 0, 1322, 0, 1400, 0, 1226, 0, 1016, 0, 1148, 1324, 1190, 1408, 1358, 1744, 1544, 1630, 1316, 1417, 1376, 1537, 0, 1288, 0, 1264, 0, 0, 0, 0, 1568, 1192, 0, 0, 1760, 1333, 1208, 1444, 1430, 0, 1346, 0, 1010, 1048, 0, 1519, 0]
def v128 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1950, 1956, 1968, 1263, 0, 1650, 1356, 0, 1536, 1371, 0, 0, 1734, 0, 1347, 1722, 0, 0, 0, 0, 0, 1344, 1230, 1731, 0, 1335, 1455, 1452, 1446, 1920, 1410, 0, 1752, 0, 0, 0, 1302, 0, 1320, 1425, 1635, 1326, 1680, 1416, 1374, 1776, 1365, 0, 0, 1443, 1428, 0, 1824]
def v129 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1962, 1980, 2016, 0, 1746, 0, 0, 2304, 0, 1440, 1665, 0, 1800, 0, 1368, 1764, 0]
def v130 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1998, 2052, 2160, 0, 0]
def v131 : PackedVec.Vec 40 := PackedVec.make 40 [0, 2592]
def v132 : PackedVec.Vec 40 := PackedVec.make 40 []
def v133 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1946, 1948, 1952, 1312, 1328, 1441, 1262, 1228, 1322, 1348, 2048, 0, 1226, 1075, 1664, 1708, 1310, 1729, 1352, 1732, 1520, 1744, 1625, 1792, 1640, 1417, 1538, 1537, 1292, 1450, 1442, 1345, 1394, 1330, 1526, 1351, 1730, 1192, 1736, 1285, 1760, 1333, 1370, 1444, 1430, 0, 1346, 1558, 1334, 1372, 1448, 1600, 1256]
def v134 : PackedVec.Vec 40 := PackedVec.make 40 [1729, 1946, 1948, 1952, 1744, 1760, 1792, 1640, 1444, 1538, 1537, 2048, 1558, 1442, 1372, 1664, 1708, 1526]
def v135 : PackedVec.Vec 40 := PackedVec.make 40 [1792, 1946, 1948, 1952, 1744, 2048]
def v136 : PackedVec.Vec 40 := PackedVec.make 40 [1948, 2048]
def v137 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1950, 1956, 1968, 1425, 1635, 1731, 1680, 1416, 1536, 1776, 1446, 1920, 1734, 1443, 1752, 1722, 1824]
def v138 : PackedVec.Vec 40 := PackedVec.make 40 [1920, 1950, 1956, 1968, 1776, 1824]
def v139 : PackedVec.Vec 40 := PackedVec.make 40 [1956, 1968]
def v140 : PackedVec.Vec 40 := PackedVec.make 40 [0, 1962, 2304, 2016, 1764, 1746]
def v141 : PackedVec.Vec 40 := PackedVec.make 40 [2304, 2016]
def v142 : PackedVec.Vec 40 := PackedVec.make 40 [2052, 2160]
def v143 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 2435, 0, 0, 1952, 0, 2440, 0, 0, 2200, 1958, 2688, 1960, 1475, 0, 1963, 1964, 0, 1723, 0, 1968, 1969, 1970, 0, 0, 0, 2460, 0, 1976, 0, 0, 1736, 0, 1981, 1982, 0, 0, 0, 0, 0, 1745, 2475, 1747, 0, 0, 1750, 0, 0, 0, 2240, 3456, 0, 2000, 2001, 0, 1760, 2004, 1762, 0, 2736, 1765, 1766, 2496, 1768, 0, 0, 1771, 0, 2016, 2017, 2018, 2019, 2020, 1778, 2022, 2023, 2024, 0, 0, 0, 0, 2272, 0, 0, 2275, 0, 2520, 0, 1793, 2280, 0, 2282, 0, 0, 1799, 0, 2044, 1802, 2289, 0, 2048, 2049, 2050, 1808, 0, 2296, 2054, 0, 2056, 1328, 2058, 0, 0, 2304, 2305, 2306, 2307, 2308, 0, 2310, 0, 2312, 0, 2071, 2072, 2316, 2560, 1832, 0, 2320, 0, 2808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2090, 0, 1606, 2336, 0, 0, 1853, 0, 0, 0, 3072, 1615, 0, 0, 0, 1862, 0, 2593, 2594, 2595, 2596, 0, 2598, 0, 2600, 0, 0, 1874, 2604, 2119, 0, 0, 2608, 0, 0, 2368, 0, 0, 2128, 1400, 2616, 0, 2132, 0, 0, 1892, 0, 0, 2624, 1896, 1897, 1898, 2628, 0, 0, 2145, 0, 1904, 0, 1420, 1664, 2880, 1666, 1424, 2640, 1426, 1670, 2400, 0, 1430, 0, 2161, 2162, 2163, 2164, 2165, 2166, 1924, 2168, 2169, 2170, 1928, 2172, 0, 1688, 0, 2176, 1448, 2664, 0, 2180, 0, 0, 0, 2184, 1456, 0]
def v144 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 1952, 1960, 1976, 1765, 2072, 2200, 1970, 0, 2048, 1666, 1874, 0, 1664, 0, 2282, 0, 0, 0, 0, 0, 2435, 2440, 1964, 0, 2024, 0, 1778, 0, 1766, 2560, 1475, 0, 0, 0, 0, 0, 0, 2176, 2165, 0, 0, 1768, 0, 1969, 0, 2044, 0, 1615, 0, 0, 0, 0, 2594, 2272, 2600, 0, 2624, 0, 0, 0, 2132, 2320, 0, 1747, 1793, 2128, 2312, 0, 1958, 0, 2000, 2056, 2168, 1420, 0, 0, 0, 2308, 0, 1456, 0, 0, 1928, 1426, 0, 0, 1688, 2161, 1892, 0, 1736, 1771, 0, 1981, 2018, 1606, 2240, 2050, 1670, 2368, 2306, 0, 1448, 1924, 1904, 2593, 0, 2596, 0, 2608, 1328, 2170, 1424, 2119, 1808, 0, 1400, 2071, 0, 1723, 1745, 2275, 0, 2296, 2162, 0, 0, 0, 0, 0, 1802, 0, 1862, 2023, 0, 2017, 2090, 1750, 1799, 1897, 2336, 0, 2054, 2164, 1898, 0, 1760, 2305, 2180, 0, 1430, 0, 1832, 1963, 1982, 2020, 1853, 1762, 0]
def v145 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 1968, 0, 0, 0, 0, 0, 2022, 3072, 0, 0, 0, 2496, 0, 0, 0, 0, 2598, 2280, 2616, 2316, 2688, 2460, 2004, 2307, 2184, 0, 0, 2163, 1896, 0, 0, 2289, 0, 2595, 0, 2604, 2049, 2640, 0, 0, 2166, 2145, 0, 2019, 0, 2001, 2058, 2172, 2400, 0, 2310]
def v146 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 2016, 0, 2475, 2520, 0, 2304, 2664, 2169, 2880, 0, 0, 2628, 0, 2736, 0]
def v147 : PackedVec.Vec 40 := PackedVec.make 40 [0, 3456, 0, 0, 0, 2808]
def v148 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0]
def v149 : PackedVec.Vec 40 := PackedVec.make 40 [2593, 2594, 2596, 2600, 2608, 2624, 2170, 2072, 2200, 2132, 2320, 2048, 2071, 1874, 2128, 2312, 2275, 2282, 2296, 2162, 2056, 2168, 1420, 2435, 2440, 1964, 2308, 2024, 2023, 1778, 2017, 2090, 2560, 1799, 1897, 2336, 2161, 2054, 2164, 1898, 2176, 2165, 2305, 2180, 1768, 2240, 2050, 1832, 2368, 2306, 2020, 1853, 1924, 1904]
def v150 : PackedVec.Vec 40 := PackedVec.make 40 [2593, 2594, 2596, 2600, 2608, 2624, 2440, 2180, 2308, 2240, 2320, 2048, 2368, 2306, 2560, 2312, 2275, 2336]
def v151 : PackedVec.Vec 40 := PackedVec.make 40 [2593, 2594, 2596, 2600, 2608, 2624]
def v152 : PackedVec.Vec 40 := PackedVec.make 40 [2608, 2624]
def v153 : PackedVec.Vec 40 := PackedVec.make 40 [2595, 2598, 2604, 2616, 2640, 2688, 2460, 2166, 2307, 2184, 3072, 0, 2163, 2058, 2496, 2400, 2289, 2310]
def v154 : PackedVec.Vec 40 := PackedVec.make 40 [2595, 2598, 2604, 2616, 3072, 2688]
def v155 : PackedVec.Vec 40 := PackedVec.make 40 [3072, 2688]
def v156 : PackedVec.Vec 40 := PackedVec.make 40 [2520, 0, 2628, 2664, 2736, 2880]
def v157 : PackedVec.Vec 40 := PackedVec.make 40 [2736, 2880]
def v158 : PackedVec.Vec 40 := PackedVec.make 40 [0, 3456]
def v159 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 3892, 0, 0, 3409, 3896, 0, 0, 2684, 3900, 3172, 3416, 0, 3904, 2690, 0, 0, 0, 3423, 2695, 2696, 3912, 0, 2456, 0, 0, 2702, 0, 2704, 2705, 0, 2464, 2465, 3924, 0, 0, 3198, 0, 3200, 3444, 0, 0, 0, 2476, 2720, 3936, 0, 0, 0, 0, 0, 0, 3457, 3458, 3459, 3460, 0, 3462, 0, 3464, 3465, 0, 0, 3468, 2740, 0, 2742, 3472, 2744, 3960, 0, 2504, 2748, 0, 2750, 0, 2752, 2024, 5184, 0, 0, 0, 0, 3488, 0, 0, 0, 0, 3250, 0, 0, 0, 2525, 3255, 0, 2771, 0, 2530, 3260, 3504, 0, 2534, 0, 2050, 0, 3996, 0, 0, 3270, 0, 0, 0, 3031, 0, 0, 3520, 0, 0, 3280, 3038, 0, 3040, 0, 3528, 2800, 0, 0, 2560, 0, 0, 2320, 2564, 0, 3052, 2810, 0, 2812, 0, 3300, 0, 2816, 4032, 0, 0, 2820, 0, 0, 3552, 0, 0, 0, 0, 0, 3072, 3073, 3074, 3075, 3076, 2834, 0, 0, 0, 0, 2596, 2840, 0, 0, 2600, 0, 3088, 0, 2847, 0, 0, 2850, 2608, 2609, 0, 0, 3584, 0, 0, 0, 0, 2860, 0, 4320, 0, 0, 0, 2380, 2624, 3840, 0, 2870, 3600, 0, 3116, 3360, 0, 2147, 0, 2392, 0, 2880, 4096, 2882, 2883, 2884, 0, 2886, 2644, 2888, 4104, 2890, 2648, 3135, 3136, 0, 2895, 2896, 2168, 0, 2656, 2900, 0, 2416, 2660, 2904, 0, 0, 4608, 0, 0, 2910, 2668, 2912, 0, 0, 2672]
def v160 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3892, 3896, 3904, 2705, 0, 0, 3172, 2456, 0, 2534, 4096, 0, 0, 0, 0, 2525, 0, 2810, 2704, 3464, 3040, 0, 0, 0, 0, 2024, 3076, 2750, 0, 0, 2560, 2690, 2464, 0, 3052, 2702, 3460, 0, 0, 0, 0, 0, 2740, 2564, 0, 0, 2530, 3116, 3073, 2744, 0, 3200, 0, 0, 0, 2600, 0, 2624, 0, 2720, 0, 0, 2320, 2696, 2476, 0, 0, 0, 3409, 3416, 0, 3458, 0, 2168, 2392, 2840, 3250, 3584, 3280, 2672, 0, 2912, 0, 2900, 2884, 2609, 3031, 2660, 2890, 0, 2812, 2465, 3472, 0, 0, 2504, 0, 0, 2050, 0, 0, 0, 2668, 0, 2896, 2147, 0, 0, 2596, 0, 2608, 0, 2656, 2882, 0, 0, 2644, 0, 2800, 2684, 2695, 0, 0, 0, 0, 2648, 2380, 2816, 0, 3488, 3088, 3260, 0, 2834, 2752, 3074, 0, 0, 0, 2771, 0, 0, 3457, 0, 3136, 2870, 0, 0, 3520, 0, 2416, 2888, 2860, 0, 0, 0, 0, 0, 0, 3038]
def v161 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3900, 3912, 3936, 3255, 0, 3300, 3198, 0, 3072, 2742, 0, 0, 3468, 0, 3423, 3444, 0, 0, 0, 0, 0, 0, 0, 3462, 0, 0, 2910, 2904, 3135, 3840, 2820, 0, 3504, 0, 0, 0, 2847, 0, 2883, 2850, 3270, 2895, 3360, 3075, 2748, 3552, 3459, 0, 0, 2886, 0, 0]
def v162 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3924, 3960, 4032, 0, 0, 0, 0, 4608, 0, 2880, 0, 0, 3600, 0, 3465, 3528]
def v163 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3996, 4104, 4320, 0]
def v164 : PackedVec.Vec 40 := PackedVec.make 40 [5184, 0]
def v165 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3892, 3896, 3904, 2705, 2656, 2882, 3172, 2456, 2644, 2696, 4096, 2684, 2695, 0, 3409, 3416, 0, 3458, 2704, 3464, 3040, 3488, 3250, 3584, 3280, 2834, 3076, 3074, 0, 2900, 2884, 2771, 3031, 2660, 3457, 2702, 3460, 2870, 3472, 0, 3520, 2504, 2740, 2888, 2860, 0, 2530, 3116, 3073, 2744, 2896, 3200]
def v166 : PackedVec.Vec 40 := PackedVec.make 40 [3457, 3458, 3892, 3896, 3904, 3488, 3520, 3584, 3280, 2888, 3076, 3074, 4096, 3116, 3073, 2771, 3409, 3416]
def v167 : PackedVec.Vec 40 := PackedVec.make 40 [4096, 3584, 3892, 3896, 3904, 3488]
def v168 : PackedVec.Vec 40 := PackedVec.make 40 [4096, 3896]
def v169 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3900, 3912, 3936, 3255, 3270, 3462, 3360, 3075, 3072, 3552, 3459, 3840, 3468, 2886, 3504, 3444]
def v170 : PackedVec.Vec 40 := PackedVec.make 40 [3459, 3840, 3900, 3912, 3936, 3552]
def v171 : PackedVec.Vec 40 := PackedVec.make 40 [3936, 3912]
def v172 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 3924, 4608, 4032, 3528]
def v173 : PackedVec.Vec 40 := PackedVec.make 40 [4032, 4608]
def v174 : PackedVec.Vec 40 := PackedVec.make 40 [4320, 4104]
def v175 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 4865, 0, 0, 0, 0, 4870, 4142, 0, 4144, 0, 4875, 3904, 5120, 0, 4636, 4880, 0, 0, 4640, 0, 3913, 4400, 0, 0, 0, 5376, 0, 3920, 0, 0, 0, 0, 3925, 3926, 0, 3928, 0, 0, 0, 3689, 0, 0, 0, 3936, 4180, 3938, 0, 3940, 3212, 0, 4672, 0, 4674, 0, 0, 4920, 0, 0, 0, 3952, 0, 0, 0, 0, 6144, 0, 3473, 0, 3961, 3962, 0, 3964, 0, 0, 0, 0, 0, 5185, 5186, 5187, 5188, 0, 5190, 3976, 5192, 5193, 0, 3494, 5196, 0, 0, 0, 5200, 0, 0, 0, 0, 0, 3748, 0, 5208, 4480, 4238, 6912, 3997, 0, 3999, 4000, 5216, 4002, 0, 3275, 0, 0, 4736, 4251, 0, 3524, 0, 3526, 4256, 5472, 4015, 3530, 5232, 0, 0, 4992, 4264, 3536, 0, 4510, 0, 0, 3784, 0, 0, 0, 0, 4275, 5248, 4034, 4035, 4036, 3794, 0, 4039, 4040, 5256, 0, 0, 0, 0, 4046, 4290, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4543, 4544, 5760, 0, 3575, 0, 3577, 4550, 5280, 0, 0, 5040, 0, 0, 4800, 3586, 0, 4560, 4075, 0, 0, 4564, 4322, 0, 4324, 4325, 4326, 3841, 4328, 0, 4330, 4088, 4332, 0, 3848, 4578, 4336, 0, 0, 4096, 4340, 0, 3856, 4100, 4344, 3616, 0, 0, 4105, 4592, 0, 4108, 4352, 0, 3625, 4112, 5328, 0, 0, 0, 4360, 0, 0, 0, 0, 4608, 4609, 4610, 4611, 4612, 3155, 4614, 0, 4616]
def v176 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 3904, 3920, 3952, 3530, 4144, 4400, 3940, 0, 4096, 3575, 3748, 0, 4543, 0, 4564, 0, 0, 0, 3526, 4865, 4870, 4880, 3928, 0, 0, 0, 0, 0, 0, 5120, 0, 0, 4510, 0, 0, 3275, 0, 4352, 4330, 0, 0, 3536, 3913, 3938, 0, 4088, 0, 3473, 0, 0, 5185, 0, 5188, 4544, 5200, 4325, 5248, 0, 0, 0, 4264, 4640, 0, 3494, 3586, 4256, 0, 0, 0, 0, 4000, 4112, 4336, 0, 0, 0, 0, 4616, 0, 3155, 4609, 0, 3856, 0, 0, 0, 4105, 4322, 3784, 0, 0, 0, 3925, 3962, 4036, 3212, 4480, 4100, 0, 4736, 4612, 0, 3625, 3848, 0, 5186, 0, 5192, 0, 5216, 0, 4340, 3577, 4238, 3616, 0, 4015, 4142, 0, 3689, 3976, 4550, 3997, 4592, 4324, 0, 0, 0, 0, 0, 0, 0, 0, 4046, 3961, 4034, 4180, 0, 3841, 3794, 4672, 0, 4108, 4328, 4039, 0, 0, 4610, 4360, 0, 4075, 0, 4636, 3926, 3964, 4040, 0, 3524]
def v177 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 3936, 0, 0, 0, 0, 0, 0, 6144, 0, 0, 0, 4992, 0, 0, 5187, 0, 5196, 4560, 5232, 4875, 5376, 4920, 4251, 4614, 4611, 0, 0, 4326, 4035, 0, 0, 4578, 0, 5190, 0, 5208, 0, 5280, 3999, 0, 4332, 4290, 0, 0, 4674, 4002, 0, 4344, 4800, 0]
def v178 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 4275, 0, 5193, 5040, 0, 4608, 5328, 0, 5760, 0, 0, 5256, 0, 5472]
def v179 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 6912, 0, 0, 0]
def v180 : PackedVec.Vec 40 := PackedVec.make 40 [5185, 5186, 5188, 5192, 5200, 5216, 5248, 4340, 4144, 4400, 4264, 4640, 4096, 4142, 3748, 4256, 4543, 4550, 4564, 4592, 4324, 4112, 4336, 4865, 4870, 4880, 3928, 4616, 0, 4046, 4609, 4034, 4180, 5120, 3841, 3794, 4672, 4322, 4108, 4328, 4039, 4352, 4330, 4610, 4360, 3536, 4480, 4100, 4636, 4736, 4612, 4040, 3625, 3848]
def v181 : PackedVec.Vec 40 := PackedVec.make 40 [5185, 5186, 5188, 5192, 5200, 5216, 5248, 4880, 4360, 4616, 4480, 4640, 4636, 4736, 4612, 5120, 4543, 4550]
def v182 : PackedVec.Vec 40 := PackedVec.make 40 [5248, 5186, 5188, 5192, 5200, 5216]
def v183 : PackedVec.Vec 40 := PackedVec.make 40 [5248, 5216]
def v184 : PackedVec.Vec 40 := PackedVec.make 40 [5187, 5190, 5196, 5208, 5232, 5280, 5376, 4920, 4332, 4614, 4611, 6144, 4674, 4326, 4035, 4992, 4800, 4578]
def v185 : PackedVec.Vec 40 := PackedVec.make 40 [5376, 5190, 5196, 5208, 5232, 6144]
def v186 : PackedVec.Vec 40 := PackedVec.make 40 [5376, 6144]
def v187 : PackedVec.Vec 40 := PackedVec.make 40 [5760, 5040, 0, 5256, 5328, 5472]
def v188 : PackedVec.Vec 40 := PackedVec.make 40 [5760, 5472]
def v189 : PackedVec.Vec 40 := PackedVec.make 40 [6912, 0]
def v190 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 6811, 7784, 0, 0, 5600, 0, 0, 6818, 0, 7792, 5120, 0, 0, 0, 6825, 5368, 4883, 7800, 6100, 6344, 0, 6832, 6104, 0, 5620, 7808, 0, 5380, 5624, 0, 0, 0, 6600, 0, 0, 6846, 5632, 5390, 8064, 5392, 0, 7824, 0, 4910, 0, 0, 0, 0, 0, 0, 7104, 5404, 5405, 0, 0, 5408, 0, 5410, 0, 0, 0, 4928, 6144, 6145, 6146, 7848, 6148, 0, 6150, 0, 6152, 6396, 0, 0, 0, 0, 0, 6888, 0, 0, 0, 0, 5192, 0, 0, 0, 0, 5440, 0, 7872, 5200, 0, 0, 6175, 6176, 0, 0, 0, 0, 0, 0, 0, 6913, 6914, 6915, 6916, 5216, 6918, 5218, 6920, 6921, 0, 0, 6924, 7168, 5225, 0, 6928, 0, 0, 0, 0, 0, 0, 5720, 6936, 0, 5480, 8640, 0, 0, 6213, 0, 6944, 0, 0, 0, 7920, 5491, 0, 7680, 5008, 0, 5496, 5740, 0, 7200, 5986, 0, 0, 6232, 5504, 6720, 4291, 0, 10368, 0, 0, 0, 0, 6485, 0, 0, 0, 0, 6976, 8192, 0, 0, 5765, 6495, 0, 5768, 0, 0, 6500, 5772, 0, 5288, 0, 5776, 0, 8208, 0, 5780, 6510, 5296, 0, 6270, 0, 6272, 0, 6031, 5060, 0, 6520, 5792, 7008, 4579, 0, 0, 5068, 5312, 0, 5800, 0, 0, 0, 5075, 7992, 0, 0, 0, 0, 0, 6540, 6055, 0, 9216, 0, 0, 0, 0, 6062, 0, 0, 5336, 0, 5824, 7040, 6069, 5341, 0, 0, 5344, 6560]
def v191 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 7784, 7792, 7808, 5410, 0, 0, 6344, 0, 0, 5068, 8192, 0, 0, 0, 0, 0, 0, 5620, 5408, 6928, 0, 0, 0, 0, 0, 4291, 6152, 5986, 0, 0, 5120, 5380, 4928, 0, 6104, 5404, 6920, 0, 0, 6031, 0, 0, 5480, 6100, 4910, 6175, 5060, 6232, 6146, 0, 0, 0, 0, 0, 0, 5200, 0, 5491, 0, 5440, 0, 0, 4883, 5392, 0, 0, 0, 6811, 6818, 6832, 0, 6916, 0, 4579, 6485, 0, 6500, 7168, 6560, 5344, 0, 5824, 0, 5800, 5768, 5218, 6062, 0, 5780, 0, 5624, 6145, 6944, 0, 0, 5008, 0, 0, 0, 0, 0, 5341, 5336, 6055, 5792, 0, 0, 0, 5192, 0, 5216, 0, 5312, 0, 0, 0, 5288, 0, 5600, 5368, 5390, 0, 5765, 6913, 0, 5296, 0, 5632, 0, 6976, 6176, 6520, 0, 0, 5504, 6148, 0, 0, 0, 0, 0, 0, 6914, 0, 6272, 5740, 5405, 0, 7040, 0, 5075, 5776, 5720, 0, 0, 0, 0, 0, 5225]
def v192 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 7800, 7824, 7872, 6510, 0, 6600, 6396, 0, 6144, 6213, 0, 0, 6936, 6825, 6846, 6888, 0, 0, 0, 0, 0, 0, 0, 6924, 0, 6069, 0, 0, 6270, 7680, 0, 0, 7008, 0, 0, 0, 0, 0, 6495, 6915, 6540, 0, 6720, 6150, 5496, 7104, 6918, 0, 0, 5772, 0]
def v193 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 7848, 7920, 8064, 0, 0, 6921, 0, 9216, 0, 0, 0, 0, 7200, 0, 0]
def v194 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 7992, 8208, 8640]
def v195 : PackedVec.Vec 40 := PackedVec.make 40 (v158.vals.map fun x => 3*x)
def v196 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 7784, 7792, 7808, 5491, 5312, 5440, 6344, 0, 5288, 5392, 8192, 5368, 5390, 6811, 6818, 6913, 0, 6916, 5408, 6928, 6485, 6976, 6500, 7168, 6560, 5344, 6152, 6148, 0, 5800, 5768, 5380, 6062, 0, 6914, 5404, 6920, 6145, 6944, 6031, 7040, 5008, 5480, 6100, 5720, 6175, 5060, 6232, 6146, 6055, 5792]
def v197 : PackedVec.Vec 40 := PackedVec.make 40 [6913, 6914, 6916, 7784, 7792, 7808, 6976, 7040, 7168, 6560, 6100, 6152, 6175, 8192, 6232, 6146, 6811, 6818]
def v198 : PackedVec.Vec 40 := PackedVec.make 40 [6976, 8192, 7168, 7784, 7792, 7808]
def v199 : PackedVec.Vec 40 := PackedVec.make 40 (v136.vals.map fun x => 4*x)
def v200 : PackedVec.Vec 40 := PackedVec.make 40 [6888, 0, 0, 7800, 7824, 7872, 6915, 6540, 6924, 6720, 6150, 6144, 7104, 6918, 7680, 6936, 6825, 7008]
def v201 : PackedVec.Vec 40 := PackedVec.make 40 [7104, 6918, 7680, 7800, 7824, 7872]
def v202 : PackedVec.Vec 40 := PackedVec.make 40 (v152.vals.map fun x => 3*x)
def v203 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 6921, 7848, 9216, 8064]
def v204 : PackedVec.Vec 40 := PackedVec.make 40 (v155.vals.map fun x => 3*x)
def v205 : PackedVec.Vec 40 := PackedVec.make 40 (v157.vals.map fun x => 3*x)
def v206 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9730, 0, 0, 0, 0, 0, 0, 8279, 0, 9253, 9740, 0, 8284, 8528, 0, 7801, 8288, 0, 0, 9020, 9750, 0, 0, 0, 10240, 8540, 0, 9028, 9272, 0, 9760, 0, 0, 0, 0, 0, 9280, 10496, 0, 8068, 7826, 8313, 8800, 8072, 0, 0, 0, 0, 0, 8078, 10752, 8080, 0, 10512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8092, 7850, 8580, 7852, 0, 0, 0, 7856, 0, 0, 0, 0, 0, 0, 0, 9079, 0, 0, 0, 0, 0, 0, 9086, 0, 9088, 8360, 11520, 7876, 0, 0, 7150, 7880, 0, 8125, 7154, 0, 9100, 9344, 10560, 0, 6917, 9348, 0, 0, 10080, 0, 0, 9840, 0, 0, 9600, 0, 0, 0, 0, 7904, 0, 0, 8150, 0, 0, 0, 0, 0, 9128, 12288, 8644, 8645, 0, 7189, 8648, 0, 8650, 7922, 8652, 0, 7682, 0, 8656, 7928, 0, 0, 8660, 0, 0, 0, 0, 0, 0, 0, 10369, 10370, 10371, 10372, 8672, 10374, 0, 10376, 10377, 0, 8192, 10380, 8680, 7952, 0, 10384, 0, 10386, 0, 0, 8688, 6988, 7232, 10392, 0, 0, 0, 8938, 8210, 0, 9184, 10400, 0, 0, 0, 0, 8704, 0, 0, 0, 7250, 0, 8224, 7496, 10656, 0, 0, 10416, 0, 8960, 0, 8476, 8720, 13824, 8965, 7994, 0, 0, 0, 0, 0, 8000, 9216, 10432, 9218, 9219, 9220, 0, 9222, 6550, 9224, 0, 0, 0, 9228, 9472, 0, 8502, 9232, 0]
def v207 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 7904, 0, 8288, 8800, 7880, 0, 8192, 7150, 7496, 0, 9086, 8938, 9128, 0, 0, 0, 0, 9730, 9740, 9760, 7856, 0, 0, 0, 0, 0, 8279, 10240, 0, 0, 9020, 0, 0, 6550, 0, 8704, 8660, 0, 0, 7801, 7826, 7876, 0, 0, 0, 7189, 0, 0, 10370, 0, 10376, 9088, 10400, 8650, 10496, 0, 0, 0, 8528, 9280, 0, 6988, 0, 0, 0, 0, 0, 0, 8000, 8224, 8672, 0, 0, 0, 0, 9232, 0, 0, 9218, 0, 0, 0, 0, 8965, 8210, 8644, 8540, 0, 8645, 9028, 7850, 0, 8072, 8125, 8960, 0, 0, 9472, 9224, 0, 7250, 10369, 0, 10372, 0, 10384, 6917, 10432, 0, 8680, 7154, 8476, 7232, 0, 0, 8284, 0, 9079, 7952, 9100, 7994, 9184, 8648, 0, 0, 0, 0, 0, 0, 0, 0, 8092, 7922, 8068, 8360, 0, 7682, 0, 9344, 0, 0, 8656, 8078, 0, 0, 9220, 8720, 0, 8150, 9253, 9272, 7852, 7928, 8080, 0]
def v208 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12288, 0, 0, 0, 0, 0, 0, 10374, 0, 10392, 0, 0, 9750, 10752, 9840, 8502, 9228, 9222, 0, 0, 8652, 8313, 0, 0, 10371, 0, 10380, 0, 10416, 0, 10560, 0, 0, 0, 8580, 0, 0, 9348, 9219, 0, 8688, 9600]
def v209 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 10386, 10080, 0, 9216, 10656, 10377, 11520, 0, 0, 10512, 0]
def v210 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 13824, 0, 0]
def v211 : PackedVec.Vec 40 := PackedVec.make 40 [10369, 10370, 10372, 10376, 10384, 10400, 10432, 10496, 8680, 8288, 8800, 8528, 9280, 8192, 8284, 7496, 9079, 9086, 9100, 9128, 9184, 8648, 8224, 8672, 9730, 9740, 9760, 7856, 9232, 0, 8092, 9218, 8068, 8360, 10240, 7682, 8965, 9344, 8644, 8540, 8656, 8645, 9028, 8660, 9220, 8720, 8125, 8960, 9253, 9272, 9472, 9224, 8080, 7250]
def v212 : PackedVec.Vec 40 := PackedVec.make 40 [10369, 10370, 10372, 10376, 10384, 10400, 10432, 10496, 9760, 8720, 9232, 8960, 9280, 9272, 9472, 9224, 10240, 9086]
def v213 : PackedVec.Vec 40 := PackedVec.make 40 [10432, 10496, 10372, 10376, 10384, 10400]
def v214 : PackedVec.Vec 40 := PackedVec.make 40 (v152.vals.map fun x => 4*x)
def v215 : PackedVec.Vec 40 := PackedVec.make 40 [10371, 10374, 10380, 10392, 10416, 0, 10560, 10752, 9840, 8502, 9228, 9222, 12288, 9348, 9219, 8313, 8688, 9600]
def v216 : PackedVec.Vec 40 := PackedVec.make 40 [12288, 10752, 10380, 10392, 10416, 9600]
def v217 : PackedVec.Vec 40 := PackedVec.make 40 (v155.vals.map fun x => 4*x)
def v218 : PackedVec.Vec 40 := PackedVec.make 40 [10377, 11520, 10080, 0, 10512, 10656]
def v219 : PackedVec.Vec 40 := PackedVec.make 40 [10512, 11520]
def v220 : PackedVec.Vec 40 := PackedVec.make 40 (v158.vals.map fun x => 4*x)
def v221 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12649, 13622, 0, 15568, 0, 0, 0, 0, 0, 11200, 0, 0, 12175, 0, 0, 13636, 0, 0, 0, 15584, 12426, 10240, 0, 0, 13888, 0, 0, 0, 0, 13650, 10492, 0, 15840, 11224, 10982, 15600, 0, 12200, 15360, 12688, 10016, 0, 0, 13664, 0, 12208, 11480, 0, 0, 11240, 0, 15616, 11972, 0, 11245, 10760, 0, 11248, 12464, 0, 0, 0, 13440, 0, 0, 13200, 0, 0, 20736, 0, 0, 0, 0, 12965, 0, 0, 0, 16128, 12970, 10784, 0, 0, 0, 15648, 0, 11033, 0, 11521, 13952, 0, 16384, 11525, 0, 0, 0, 0, 0, 0, 12990, 0, 0, 14208, 11536, 10808, 0, 12025, 0, 0, 13000, 0, 11544, 10816, 0, 0, 0, 10820, 0, 0, 11552, 0, 0, 0, 16416, 0, 0, 12288, 12289, 12290, 13020, 12292, 10592, 15696, 0, 12296, 12540, 0, 0, 12300, 12544, 0, 0, 12304, 12062, 12792, 10120, 0, 0, 0, 13040, 0, 0, 0, 14016, 0, 0, 13776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10384, 11600, 0, 12331, 0, 0, 0, 0, 0, 0, 10880, 15984, 0, 0, 15744, 0, 0, 0, 12103, 0, 0, 0, 12350, 13080, 12352, 12110, 0, 0, 0, 18432, 0, 0, 0, 0, 0, 0, 10906, 0, 0, 13825, 13826, 13827, 13828, 0, 13830, 0, 13832, 0, 11890, 11648, 13836, 14080, 10436, 12138, 13840, 10682, 13842, 0, 0, 0, 0, 10688, 13848, 13120, 14336]
def v222 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 15568, 15584, 15616, 10820, 12649, 0, 12688, 11525, 0, 0, 16384, 0, 0, 0, 0, 0, 0, 11240, 10816, 0, 0, 0, 0, 0, 0, 0, 12304, 11972, 0, 0, 10240, 10760, 0, 0, 12208, 10808, 13840, 0, 0, 12062, 11245, 0, 12175, 12200, 11521, 12350, 10120, 12464, 12292, 0, 0, 0, 0, 0, 0, 0, 0, 10982, 0, 10880, 0, 0, 11224, 10784, 0, 0, 0, 13622, 13636, 13664, 0, 13832, 0, 0, 12970, 0, 13000, 14336, 13120, 10688, 0, 11648, 0, 11600, 11536, 10436, 13825, 0, 12289, 0, 11248, 12290, 13888, 0, 0, 10016, 0, 0, 12331, 0, 0, 10682, 0, 12110, 0, 0, 0, 0, 10384, 0, 11890, 0, 0, 0, 10906, 0, 0, 0, 11200, 0, 0, 0, 0, 13826, 0, 10592, 10492, 12965, 0, 13952, 12352, 13040, 0, 0, 0, 12296, 0, 11033, 12103, 0, 0, 0, 13828, 0, 12544, 11480, 12025, 0, 14080, 0, 0, 11552, 0, 0, 0, 0, 0, 0]
def v223 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 15600, 15648, 15744, 13020, 0, 13200, 12792, 0, 12288, 12426, 0, 0, 0, 13650, 0, 13776, 0, 0, 0, 0, 0, 0, 0, 13848, 0, 12138, 13827, 0, 12540, 15360, 0, 0, 14016, 0, 0, 0, 0, 0, 12990, 13830, 13080, 0, 13440, 12300, 0, 14208, 13836, 0, 0, 11544]
def v224 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 15696, 15840, 16128, 0, 0, 13842, 0, 18432, 0, 0, 0, 0, 0, 0]
def v225 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 15984, 16416]
def v226 : PackedVec.Vec 40 := PackedVec.make 40 (v189.vals.map fun x => 3*x)
def v227 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 15568, 15584, 15616, 10982, 12649, 10880, 12688, 11525, 11224, 10784, 16384, 0, 0, 13622, 13636, 13826, 0, 13832, 10816, 12965, 12970, 13952, 13000, 14336, 13120, 10688, 12304, 12296, 0, 11600, 12103, 10760, 13825, 0, 13828, 10808, 13840, 12290, 13888, 12062, 14080, 10016, 12175, 12200, 12331, 12350, 10120, 12464, 12292, 12110]
def v228 : PackedVec.Vec 40 := PackedVec.make 40 [13825, 13826, 13828, 13832, 15568, 15584, 15616, 13952, 14080, 14336, 13120, 12200, 12331, 12350, 16384, 12464, 12292, 13622]
def v229 : PackedVec.Vec 40 := PackedVec.make 40 [15616, 13952, 16384, 14336, 15568, 15584]
def v230 : PackedVec.Vec 40 := PackedVec.make 40 (v168.vals.map fun x => 4*x)
def v231 : PackedVec.Vec 40 := PackedVec.make 40 [14016, 13776, 0, 0, 15600, 15648, 15744, 13830, 13080, 13848, 13440, 12300, 13827, 14208, 13836, 15360, 0, 13650]
def v232 : PackedVec.Vec 40 := PackedVec.make 40 [15744, 14208, 13836, 15360, 15600, 15648]
def v233 : PackedVec.Vec 40 := PackedVec.make 40 (v183.vals.map fun x => 3*x)
def v234 : PackedVec.Vec 40 := PackedVec.make 40 [16128, 0, 0, 13842, 15696, 18432]
def v235 : PackedVec.Vec 40 := PackedVec.make 40 (v186.vals.map fun x => 3*x)
def v236 : PackedVec.Vec 40 := PackedVec.make 40 [15984, 16416]
def v237 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16541, 0, 18487, 19460, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18256, 0, 24576, 16558, 17288, 0, 18019, 18506, 0, 19480, 14378, 0, 17296, 16568, 0, 17056, 17300, 0, 15844, 15602, 17304, 16576, 0, 0, 17794, 0, 0, 18040, 17312, 19500, 15856, 0, 0, 0, 15860, 0, 17320, 20480, 0, 0, 0, 0, 0, 18056, 0, 18544, 0, 0, 0, 19520, 0, 20737, 20738, 20739, 20740, 0, 20742, 0, 20744, 0, 17344, 18560, 20748, 20992, 0, 0, 20752, 16136, 20754, 0, 0, 0, 16384, 17600, 20760, 16144, 17360, 0, 0, 0, 0, 0, 20768, 0, 0, 0, 20772, 16156, 0, 21504, 0, 16160, 17376, 0, 14705, 21024, 0, 0, 20784, 0, 0, 0, 0, 0, 0, 17875, 17876, 0, 16420, 0, 0, 0, 18368, 0, 20800, 16184, 0, 15700, 0, 17160, 0, 15704, 0, 0, 17408, 0, 0, 0, 0, 15712, 0, 0, 0, 0, 0, 0, 0, 0, 18151, 0, 21312, 0, 0, 0, 0, 18158, 20832, 0, 0, 0, 17920, 0, 18165, 0, 16952, 0, 17440, 0, 27648, 18172, 17930, 0, 15988, 18176, 0, 16720, 0, 23040, 0, 15752, 0, 0, 0, 0, 16000, 14300, 0, 18433, 20864, 0, 18436, 16250, 18438, 14308, 18440, 0, 0, 18200, 18444, 18688, 13829, 21120, 18448, 0, 0, 16021, 0, 18696, 0, 0, 18456, 0, 18944, 20160, 0, 0, 0, 0, 18464, 19680, 0, 0]
def v238 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16576, 17600, 18433, 0, 16384, 14300, 18151, 0, 18172, 17876, 18256, 0, 0, 0, 0, 19460, 19480, 19520, 15712, 0, 0, 15860, 0, 16541, 16558, 20480, 17875, 0, 18040, 0, 0, 13829, 0, 17408, 17320, 0, 0, 15602, 0, 15752, 0, 0, 0, 14378, 20737, 0, 20740, 0, 20752, 18176, 20800, 17300, 20992, 0, 0, 0, 17056, 18560, 0, 14705, 0, 0, 0, 0, 0, 0, 16000, 0, 17344, 0, 0, 0, 0, 18464, 0, 0, 18436, 0, 0, 0, 0, 17930, 16420, 17288, 0, 0, 18019, 18056, 15700, 0, 16144, 16250, 17920, 0, 0, 18944, 18448, 0, 0, 20738, 0, 20744, 0, 20768, 16021, 20864, 0, 17360, 14308, 16952, 0, 0, 0, 16568, 0, 18158, 0, 18200, 15988, 18368, 17296, 0, 0, 0, 0, 0, 0, 0, 0, 16184, 15844, 16136, 16720, 0, 17794, 0, 18688, 0, 0, 17312, 16156, 0, 0, 18440, 17440, 0, 18487, 18506, 18544, 15704, 15856, 16160]
def v239 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24576, 0, 0, 0, 0, 20739, 0, 20748, 0, 20784, 0, 0, 19500, 21504, 19680, 0, 18456, 18444, 0, 0, 17304, 0, 0, 0, 20742, 0, 20760, 0, 20832, 0, 21120, 0, 0, 0, 17160, 0, 0, 18696, 18438, 18165, 17376]
def v240 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 20772, 20160, 0, 0, 21312, 20754, 23040, 0, 0, 21024]
def v241 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 27648, 0]
def v242 : PackedVec.Vec 40 := PackedVec.make 40 [20737, 20738, 20740, 20744, 20752, 20768, 20800, 20864, 20992, 17360, 16576, 17600, 18433, 18560, 16384, 16568, 18151, 18158, 18172, 18200, 18256, 18368, 17296, 0, 17344, 19460, 19480, 19520, 15712, 18464, 0, 16184, 18436, 16541, 16720, 20480, 17875, 17930, 18688, 17288, 0, 17312, 18019, 18056, 17320, 18440, 17440, 16250, 18487, 18506, 18544, 18944, 18448, 16160]
def v243 : PackedVec.Vec 40 := PackedVec.make 40 [20737, 20738, 20740, 20744, 20752, 20768, 20800, 20864, 20992, 19520, 17440, 18464, 18487, 18560, 18544, 18944, 18448, 20480]
def v244 : PackedVec.Vec 40 := PackedVec.make 40 [20800, 20864, 20992, 20744, 20752, 20768]
def v245 : PackedVec.Vec 40 := PackedVec.make 40 (v183.vals.map fun x => 4*x)
def v246 : PackedVec.Vec 40 := PackedVec.make 40 [20739, 20742, 20748, 20760, 20784, 20832, 0, 21120, 21504, 19680, 0, 18456, 18444, 24576, 18696, 18438, 18165, 17376]
def v247 : PackedVec.Vec 40 := PackedVec.make 40 [20739, 24576, 21504, 20760, 20784, 20832]
def v248 : PackedVec.Vec 40 := PackedVec.make 40 (v186.vals.map fun x => 4*x)
def v249 : PackedVec.Vec 40 := PackedVec.make 40 [21312, 20754, 23040, 20160, 0, 21024]
def v250 : PackedVec.Vec 40 := PackedVec.make 40 [23040, 21024]
def v251 : PackedVec.Vec 40 := PackedVec.make 40 (v189.vals.map fun x => 4*x)
def v252 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24325, 27706, 0, 27244, 27307, 0, 24230, 31136, 24880, 0, 0, 0, 0, 0, 0, 0, 24584, 0, 21522, 22400, 0, 0, 0, 0, 24592, 24350, 25080, 27762, 0, 0, 26785, 27272, 0, 0, 25088, 0, 24726, 25892, 0, 31168, 24608, 24852, 24605, 22055, 25584, 24578, 0, 0, 0, 27776, 0, 24650, 26027, 0, 26080, 25947, 0, 27649, 27649, 29128, 27650, 24580, 28032, 0, 27651, 31680, 0, 24880, 27652, 27734, 0, 31200, 27654, 0, 0, 24643, 24577, 30720, 24578, 25376, 27656, 24690, 27819, 0, 0, 0, 0, 27328, 27659, 0, 24582, 24416, 0, 24584, 24662, 0, 0, 0, 0, 24342, 24747, 0, 24728, 31232, 27664, 23944, 24587, 32768, 27990, 23211, 0, 0, 0, 0, 0, 0, 31488, 24928, 0, 0, 27670, 0, 0, 24026, 24206, 26880, 0, 24675, 32768, 23725, 0, 27990, 24700, 24804, 28160, 25974, 24704, 41472, 0, 0, 0, 0, 0, 0, 24195, 0, 36864, 25930, 24678, 0, 0, 24197, 27680, 0, 0, 32256, 0, 25940, 0, 22742, 23147, 0, 0, 0, 0, 29128, 27650, 31296, 27652, 0, 27654, 22066, 27656, 0, 0, 23042, 27660, 27904, 25259, 24206, 27664, 32768, 0, 0, 27691, 0, 0, 0, 27672, 0, 28160, 0, 0, 24211, 24276, 0, 27680, 27776, 21922, 24218, 28672, 0, 0, 28416, 0, 23072, 0, 24274, 0, 0, 23112, 24050, 28672, 0, 26240, 26000, 28672, 26000]
def v253 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 31136, 31168, 31232, 0, 27706, 27762, 25376, 0, 24678, 24578, 32768, 24195, 0, 29128, 0, 24230, 25892, 24342, 0, 0, 0, 0, 25947, 25974, 26027, 23725, 24608, 23944, 0, 0, 22055, 0, 27307, 0, 24416, 24274, 27680, 0, 0, 24605, 23211, 24325, 24350, 24643, 23042, 24700, 0, 24928, 24584, 27649, 0, 27650, 0, 27654, 0, 27670, 0, 27734, 0, 27990, 0, 0, 24880, 22742, 24747, 0, 0, 27244, 27272, 27328, 24218, 27664, 0, 0, 25940, 0, 26000, 28672, 26240, 23112, 0, 0, 0, 24582, 23072, 0, 27650, 0, 0, 24578, 0, 0, 27776, 24026, 0, 24690, 0, 0, 24662, 0, 0, 21922, 25259, 0, 27649, 0, 27651, 0, 27659, 0, 27691, 0, 27819, 0, 23147, 24728, 0, 0, 22400, 0, 24197, 0, 24211, 27652, 0, 21522, 24580, 25930, 24577, 27904, 24704, 26080, 24804, 0, 0, 24592, 0, 22066, 24206, 26785, 0, 0, 27656, 0, 25088, 24584, 24050, 0, 28160, 0, 24587, 0, 0, 24650, 24675, 24726, 0]
def v254 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 31200, 31296, 31488, 0, 0, 27990, 25584, 0, 24880, 24852, 32768, 0, 0, 29128, 0, 27652, 0, 27664, 0, 0, 0, 0, 26000, 28672, 0, 24276, 27654, 0, 25080, 30720, 24206, 0, 28032, 0, 27656, 0, 27680, 0, 27776, 27660, 28160, 0, 26880, 0, 0, 28416, 27672, 0, 0]
def v255 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 31680, 32256, 0, 0, 28672, 0, 36864, 0, 0, 32768, 0, 0]
def v256 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0]
def v257 : PackedVec.Vec 40 := PackedVec.make 40 (v158.vals.map fun x => 12*x)
def v258 : PackedVec.Vec 40 := PackedVec.make 40 [27649, 27649, 27650, 27651, 27654, 31136, 31168, 31232, 27734, 27819, 27990, 25376, 24728, 24880, 24578, 32768, 24195, 24197, 29128, 27272, 27652, 25892, 27664, 24580, 25930, 25940, 27904, 26000, 28672, 26240, 23725, 24608, 24592, 0, 24582, 24206, 26785, 27650, 0, 27656, 24578, 27680, 24584, 27776, 24605, 28160, 24690, 24587, 24643, 24662, 24700, 24675, 24928, 25259]
def v259 : PackedVec.Vec 40 := PackedVec.make 40 [29128, 27650, 27652, 27656, 27664, 31136, 31168, 31232, 27904, 28160, 28672, 26240, 24728, 24880, 24700, 32768, 24928, 25259]
def v260 : PackedVec.Vec 40 := PackedVec.make 40 [31168, 31232, 27904, 32768, 28672, 31136]
def v261 : PackedVec.Vec 40 := PackedVec.make 40 (v136.vals.map fun x => 16*x)
def v262 : PackedVec.Vec 40 := PackedVec.make 40 [29128, 28032, 27652, 27656, 27664, 31200, 31296, 31488, 27660, 28160, 28672, 26880, 24276, 27654, 28416, 32768, 30720, 24206]
def v263 : PackedVec.Vec 40 := PackedVec.make 40 [31296, 31488, 28416, 32768, 30720, 31200]
def v264 : PackedVec.Vec 40 := PackedVec.make 40 [31296, 32768]
def v265 : PackedVec.Vec 40 := PackedVec.make 40 [36864, 32256, 0, 32768, 28672, 0]
def v266 : PackedVec.Vec 40 := PackedVec.make 40 [36864, 32768]
def v267 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41558, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41643, 0, 0, 36865, 0, 38838, 0, 0, 33082, 36867, 0, 0, 36974, 41728, 38920, 0, 43691, 36870, 0, 0, 37320, 41600, 0, 0, 0, 0, 0, 37035, 0, 0, 0, 0, 0, 36875, 0, 32867, 36512, 0, 0, 0, 49152, 34816, 33116, 0, 34576, 0, 0, 35551, 36038, 0, 37012, 34596, 41984, 37206, 38960, 0, 39934, 0, 0, 0, 0, 0, 36295, 0, 0, 0, 34112, 0, 36894, 43691, 0, 0, 0, 42624, 0, 0, 36309, 0, 36942, 0, 0, 36922, 0, 36316, 35677, 41664, 36326, 0, 0, 0, 36410, 42240, 0, 35840, 39000, 0, 32900, 36896, 0, 33174, 43691, 33904, 41515, 0, 31720, 37547, 0, 36979, 34640, 55296, 40960, 36344, 37320, 0, 0, 41600, 0, 32282, 0, 36872, 0, 0, 36112, 33440, 37547, 0, 37088, 46080, 0, 36907, 0, 32858, 0, 37035, 39040, 0, 55296, 41473, 41474, 0, 41476, 34562, 41478, 0, 41480, 0, 36865, 36866, 41484, 41728, 0, 0, 41488, 36872, 0, 0, 34688, 37888, 37120, 37092, 41496, 36880, 41984, 0, 0, 0, 0, 36400, 41504, 36888, 0, 37376, 49152, 32366, 0, 42240, 0, 36896, 0, 36438, 32904, 0, 37016, 36879, 41520, 0, 32288, 37392, 34720, 32067, 0, 0, 0, 0, 0, 0, 0, 37888, 0, 0, 41536, 34987, 0, 0, 0, 0, 0, 32883, 43008, 38230, 33451, 39360, 0, 34667, 43008, 0, 0]
def v268 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 41515, 41558, 41643, 0, 36942, 37016, 36866, 0, 32904, 0, 43691, 0, 36344, 38838, 36512, 0, 0, 0, 0, 38920, 38960, 39040, 34596, 0, 0, 31720, 0, 33082, 33116, 40960, 36865, 0, 36410, 0, 0, 32366, 36907, 34816, 34640, 0, 0, 0, 0, 32858, 0, 0, 0, 39934, 41474, 0, 41480, 0, 41504, 36872, 41600, 36894, 41984, 36979, 0, 37320, 34112, 37120, 33174, 0, 0, 0, 0, 36326, 0, 36438, 34562, 0, 34688, 0, 0, 0, 34667, 38230, 34987, 0, 36872, 0, 0, 0, 0, 0, 36867, 34576, 0, 0, 36038, 36112, 37035, 0, 32288, 0, 35840, 0, 32883, 37888, 36896, 41473, 0, 41476, 0, 41488, 0, 41536, 36879, 41728, 36922, 34720, 37092, 33904, 0, 0, 0, 36295, 0, 36316, 0, 36400, 32282, 36870, 0, 36865, 0, 0, 0, 37206, 0, 35551, 0, 0, 0, 0, 33440, 0, 35677, 0, 37376, 0, 36875, 0, 33451, 0, 32067, 36880, 37547, 0, 36974, 37012, 37088, 32867, 32900]
def v269 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 41600, 41728, 41984, 0, 0, 37320, 0, 49152, 0, 0, 43691, 0, 41478, 0, 41496, 0, 0, 0, 0, 39000, 43008, 39360, 0, 0, 36888, 0, 0, 36309, 0, 0, 0, 41484, 0, 41520, 0, 41664, 0, 42240, 37035, 0, 37547, 0, 0, 0, 37392, 37888, 36896]
def v270 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 42240, 43008, 0, 0, 0, 42624, 49152, 46080, 0, 43691]
def v271 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 55296]
def v272 : PackedVec.Vec 40 := PackedVec.make 40 (v158.vals.map fun x => 16*x)
def v273 : PackedVec.Vec 40 := PackedVec.make 40 [41473, 41474, 41476, 41480, 41488, 41504, 41536, 41600, 41728, 41984, 36979, 37092, 37320, 36866, 37120, 33174, 36295, 43691, 36316, 36344, 38838, 36512, 36870, 34562, 36865, 34688, 38920, 38960, 39040, 34667, 38230, 34987, 31720, 36872, 33082, 33440, 40960, 36865, 0, 37376, 34576, 36875, 32366, 36907, 36112, 37035, 36880, 37547, 0, 36974, 37012, 37088, 37888, 36896]
def v274 : PackedVec.Vec 40 := PackedVec.make 40 [41473, 41474, 41476, 41480, 41488, 41504, 41536, 41600, 41728, 41984, 39040, 37547, 38230, 36974, 37120, 37088, 37888, 43691]
def v275 : PackedVec.Vec 40 := PackedVec.make 40 [41536, 41600, 41728, 41984, 41488, 43691]
def v276 : PackedVec.Vec 40 := PackedVec.make 40 [41728, 43691]
def v277 : PackedVec.Vec 40 := PackedVec.make 40 [0, 41478, 41484, 41496, 41520, 0, 41664, 41600, 42240, 43008, 39360, 37547, 37320, 36888, 49152, 37392, 37888, 43691]
def v278 : PackedVec.Vec 40 := PackedVec.make 40 [41664, 41600, 49152, 43008, 41520, 43691]
def v279 : PackedVec.Vec 40 := PackedVec.make 40 [49152, 43691]
def v280 : PackedVec.Vec 40 := PackedVec.make 40 [0, 42624, 49152, 46080, 0, 43691]
def v281 : PackedVec.Vec 40 := PackedVec.make 40 [49152, 46080]
def v282 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49456, 0, 62464, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 55980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62976, 0, 49856, 0, 0, 0, 0, 0, 55340, 0, 47677, 48650, 0, 55412, 48052, 0, 53515, 54488, 0, 54614, 0, 0, 49350, 48460, 65536, 62272, 0, 49760, 0, 0, 55980, 0, 49400, 0, 0, 0, 56320, 0, 51948, 0, 49408, 0, 82944, 0, 0, 0, 0, 51845, 0, 48387, 0, 0, 0, 0, 0, 0, 48390, 0, 0, 49184, 73728, 48700, 51860, 50160, 49356, 55524, 0, 0, 0, 0, 53083, 53570, 55360, 54544, 0, 0, 0, 0, 64512, 50176, 0, 0, 51880, 49452, 0, 51784, 45484, 0, 46294, 62336, 0, 49216, 0, 49704, 0, 49210, 0, 55297, 58256, 55299, 55300, 49156, 62592, 0, 55304, 0, 0, 0, 55308, 55552, 44132, 0, 55312, 49300, 0, 52054, 0, 0, 46084, 52160, 55320, 51894, 55808, 0, 55297, 55298, 55297, 55298, 55328, 58256, 65536, 55300, 0, 49160, 0, 56064, 55382, 0, 0, 55302, 0, 63360, 0, 0, 55344, 49760, 0, 55304, 56320, 55468, 0, 0, 0, 62400, 48422, 55308, 48552, 0, 0, 0, 55360, 49286, 55552, 49154, 43844, 61440, 48436, 49156, 57344, 0, 0, 55312, 0, 49380, 56832, 55638, 0, 0, 0, 0, 0, 0, 48548, 0, 0, 54656, 0, 55318, 46224, 0, 48100, 49164, 57344, 48832, 0, 0, 52480, 49168, 52000, 49324, 57344, 0, 52000, 0]
def v283 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 62272, 62336, 62464, 0, 55412, 55524, 0, 0, 49356, 49156, 65536, 48390, 0, 58256, 0, 48460, 51784, 0, 0, 0, 0, 0, 51894, 51948, 52054, 0, 49216, 0, 0, 0, 55297, 0, 54614, 0, 48832, 48548, 55360, 0, 0, 49210, 0, 48650, 48700, 49286, 46084, 49400, 0, 49856, 0, 55298, 0, 55300, 0, 55308, 0, 55340, 0, 55468, 0, 55980, 0, 0, 49760, 45484, 0, 0, 0, 54488, 54544, 54656, 48436, 55328, 0, 0, 51880, 0, 52000, 57344, 52480, 46224, 0, 0, 0, 49164, 0, 0, 55300, 0, 0, 49156, 0, 0, 55552, 48052, 0, 49380, 0, 0, 49324, 0, 0, 43844, 55297, 0, 55298, 0, 55302, 0, 55318, 0, 55382, 0, 55638, 0, 46294, 49456, 0, 0, 48387, 0, 53083, 0, 48422, 55304, 0, 51845, 49160, 51860, 49154, 55808, 49408, 52160, 0, 0, 47677, 49184, 0, 44132, 53515, 53570, 0, 0, 55312, 0, 50176, 49168, 48100, 0, 56320, 0, 0, 0, 0, 49300, 49350, 49452]
def v284 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 62400, 62592, 62976, 0, 0, 55980, 55299, 0, 49760, 49704, 65536, 0, 0, 58256, 0, 55304, 0, 0, 0, 0, 0, 0, 52000, 57344, 0, 48552, 55308, 0, 50160, 61440, 55297, 0, 56064, 0, 55312, 0, 55360, 0, 55552, 55320, 56320, 0, 0, 0, 0, 56832, 55344, 0]
def v285 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 63360, 64512, 0, 0, 57344, 0, 73728, 0, 0, 65536, 0]
def v286 : PackedVec.Vec 40 := PackedVec.make 40 (v189.vals.map fun x => 12*x)
def v287 : PackedVec.Vec 40 := PackedVec.make 40 [55297, 55298, 55298, 55300, 55302, 55308, 62272, 62336, 62464, 55468, 55638, 55980, 46294, 49456, 49760, 49156, 65536, 48390, 53083, 58256, 54544, 55304, 51784, 55328, 49160, 51860, 51880, 55808, 52000, 57344, 52480, 46224, 49216, 49184, 0, 49164, 55297, 53570, 55300, 0, 55312, 49156, 55360, 49168, 55552, 49210, 56320, 49380, 48700, 49286, 49324, 49400, 49350, 49856]
def v288 : PackedVec.Vec 40 := PackedVec.make 40 [55297, 58256, 55300, 55304, 55312, 55328, 62272, 62336, 62464, 55808, 56320, 57344, 52480, 49456, 49760, 49400, 65536, 49856]
def v289 : PackedVec.Vec 40 := PackedVec.make 40 [62272, 62336, 62464, 55808, 65536, 57344]
def v290 : PackedVec.Vec 40 := PackedVec.make 40 (v168.vals.map fun x => 16*x)
def v291 : PackedVec.Vec 40 := PackedVec.make 40 [55297, 58256, 56064, 55304, 55312, 0, 62400, 62592, 62976, 55320, 56320, 57344, 55299, 48552, 55308, 56832, 65536, 61440]
def v292 : PackedVec.Vec 40 := PackedVec.make 40 [62400, 62592, 62976, 56832, 65536, 61440]
def v293 : PackedVec.Vec 40 := PackedVec.make 40 [65536, 62592]
def v294 : PackedVec.Vec 40 := PackedVec.make 40 [0, 73728, 64512, 0, 65536, 57344]
def v295 : PackedVec.Vec 40 := PackedVec.make 40 [65536, 73728]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd0 : PreparedGroups.GData 40 5 := ⟨v0,#[v1, v2, v3, v4, v5],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd1 : PreparedGroups.GData 40 5 := ⟨v6,#[v7, v8, v9, v10, v11],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd2 : PreparedGroups.GData 40 5 := ⟨v12,#[v13, v14, v15, v16, v17],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd3 : PreparedGroups.GData 40 5 := ⟨v18,#[v19, v20, v21, v22, v23],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd4 : PreparedGroups.GData 40 5 := ⟨v24,#[v25, v26, v27, v28, v29],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd5 : PreparedGroups.GData 40 5 := ⟨v30,#[v31, v32, v33, v34, v35],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd6 : PreparedGroups.GData 40 5 := ⟨v36,#[v37, v38, v39, v40, v41],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd7 : PreparedGroups.GData 40 5 := ⟨v42,#[v43, v44, v45, v46, v47],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd8 : PreparedGroups.GData 40 5 := ⟨v48,#[v49, v50, v51, v52, v53],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd9 : PreparedGroups.GData 40 5 := ⟨v54,#[v55, v56, v57, v58, v59],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd10 : PreparedGroups.GData 40 5 := ⟨v60,#[v61, v62, v63, v64, v65],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd11 : PreparedGroups.GData 40 5 := ⟨v66,#[v67, v68, v69, v70, v71],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd12 : PreparedGroups.GData 40 5 := ⟨v72,#[v73, v74, v75, v76, v77],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd13 : PreparedGroups.GData 40 5 := ⟨v78,#[v79, v80, v81, v82, v83],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd14 : PreparedGroups.GData 40 5 := ⟨v84,#[v85, v86, v87, v88, v89],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd15 : PreparedGroups.GData 40 5 := ⟨v90,#[v91, v92, v93, v94, v95],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd16 : PreparedGroups.GData 40 5 := ⟨v96,#[v97, v98, v99, v100, v101],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd17 : PreparedGroups.GData 40 5 := ⟨v102,#[v103, v104, v105, v106, v107],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd18 : PreparedGroups.GData 40 5 := ⟨v108,#[v109, v110, v111, v112, v113],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd19 : PreparedGroups.GData 40 5 := ⟨v114,#[v115, v116, v117, v118, v119],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd20 : PreparedGroups.GData 40 5 := ⟨v120,#[v121, v122, v123, v124, v125],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd21 : PreparedGroups.GData 40 5 := ⟨v126,#[v127, v128, v129, v130, v131],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd22 : PreparedGroups.GData 40 5 := ⟨v143,#[v144, v145, v146, v147, v148],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd23 : PreparedGroups.GData 40 5 := ⟨v159,#[v160, v161, v162, v163, v164],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd24 : PreparedGroups.GData 40 5 := ⟨v175,#[v176, v177, v178, v179, v148],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd25 : PreparedGroups.GData 40 5 := ⟨v190,#[v191, v192, v193, v194, v195],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd26 : PreparedGroups.GData 40 5 := ⟨v206,#[v207, v208, v209, v210, v148],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd27 : PreparedGroups.GData 40 5 := ⟨v221,#[v222, v223, v224, v225, v226],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd28 : PreparedGroups.GData 40 5 := ⟨v237,#[v238, v239, v240, v241, v148],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd29 : PreparedGroups.GData 40 5 := ⟨v252,#[v253, v254, v255, v256, v257],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd30 : PreparedGroups.GData 40 5 := ⟨v267,#[v268, v269, v270, v271, v272],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd31 : PreparedGroups.GData 40 5 := ⟨v282,#[v283, v284, v285, v256, v286],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd0 : PreparedGroups.PData 40 5 := ⟨gd21,#[#[v127, v133, v134, v135, v136], #[v132, v128, v137, v138, v139], #[v132, v132, v129, v140, v141], #[v132, v132, v132, v130, v142], #[v132, v132, v132, v132, v131]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd1 : PreparedGroups.PData 40 5 := ⟨gd22,#[#[v144, v149, v150, v151, v152], #[v132, v145, v153, v154, v155], #[v132, v132, v146, v156, v157], #[v132, v132, v132, v147, v158], #[v132, v132, v132, v132, v148]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd2 : PreparedGroups.PData 40 5 := ⟨gd23,#[#[v160, v165, v166, v167, v168], #[v132, v161, v169, v170, v171], #[v132, v132, v162, v172, v173], #[v132, v132, v132, v163, v174], #[v132, v132, v132, v132, v164]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd3 : PreparedGroups.PData 40 5 := ⟨gd24,#[#[v176, v180, v181, v182, v183], #[v132, v177, v184, v185, v186], #[v132, v132, v178, v187, v188], #[v132, v132, v132, v179, v189], #[v132, v132, v132, v132, v148]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd4 : PreparedGroups.PData 40 5 := ⟨gd25,#[#[v191, v196, v197, v198, v199], #[v132, v192, v200, v201, v202], #[v132, v132, v193, v203, v204], #[v132, v132, v132, v194, v205], #[v132, v132, v132, v132, v195]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd5 : PreparedGroups.PData 40 5 := ⟨gd26,#[#[v207, v211, v212, v213, v214], #[v132, v208, v215, v216, v217], #[v132, v132, v209, v218, v219], #[v132, v132, v132, v210, v220], #[v132, v132, v132, v132, v148]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd6 : PreparedGroups.PData 40 5 := ⟨gd27,#[#[v222, v227, v228, v229, v230], #[v132, v223, v231, v232, v233], #[v132, v132, v224, v234, v235], #[v132, v132, v132, v225, v236], #[v132, v132, v132, v132, v226]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd7 : PreparedGroups.PData 40 5 := ⟨gd28,#[#[v238, v242, v243, v244, v245], #[v132, v239, v246, v247, v248], #[v132, v132, v240, v249, v250], #[v132, v132, v132, v241, v251], #[v132, v132, v132, v132, v148]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd8 : PreparedGroups.PData 40 5 := ⟨gd29,#[#[v253, v258, v259, v260, v261], #[v132, v254, v262, v263, v264], #[v132, v132, v255, v265, v266], #[v132, v132, v132, v256, v148], #[v132, v132, v132, v132, v257]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd9 : PreparedGroups.PData 40 5 := ⟨gd30,#[#[v268, v273, v274, v275, v276], #[v132, v269, v277, v278, v279], #[v132, v132, v270, v280, v281], #[v132, v132, v132, v271, v272], #[v132, v132, v132, v132, v272]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd10 : PreparedGroups.PData 40 5 := ⟨gd31,#[#[v283, v287, v288, v289, v290], #[v132, v284, v291, v292, v293], #[v132, v132, v285, v294, v295], #[v132, v132, v132, v256, v148], #[v132, v132, v132, v132, v286]],by decide +kernel⟩

lemma checked_raw_zero : ∀ r : Fin 243, U 30 table 0 r.val=0 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req44 : gd0.raw.vals = row 44 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req45 : gd1.raw.vals = row 45 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req46 : gd2.raw.vals = row 46 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req47 : gd3.raw.vals = row 47 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req48 : gd4.raw.vals = row 48 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req49 : gd5.raw.vals = row 49 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req50 : gd6.raw.vals = row 50 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req51 : gd7.raw.vals = row 51 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req52 : gd8.raw.vals = row 52 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req53 : gd9.raw.vals = row 53 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req54 : gd10.raw.vals = row 54 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req55 : gd11.raw.vals = row 55 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req56 : gd12.raw.vals = row 56 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req57 : gd13.raw.vals = row 57 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req58 : gd14.raw.vals = row 58 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req59 : gd15.raw.vals = row 59 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req60 : gd16.raw.vals = row 60 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req61 : gd17.raw.vals = row 61 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req62 : gd18.raw.vals = row 62 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req63 : gd19.raw.vals = row 63 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req64 : gd20.raw.vals = row 64 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq22 : pd0.group.raw.vals = maskedRow 22 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq23 : pd1.group.raw.vals = maskedRow 23 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq24 : pd2.group.raw.vals = maskedRow 24 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq25 : pd3.group.raw.vals = maskedRow 25 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq26 : pd4.group.raw.vals = maskedRow 26 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq27 : pd5.group.raw.vals = maskedRow 27 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq28 : pd6.group.raw.vals = maskedRow 28 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq29 : pd7.group.raw.vals = maskedRow 29 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq30 : pd8.group.raw.vals = maskedRow 30 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq31 : pd9.group.raw.vals = maskedRow 31 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq32 : pd10.group.raw.vals = maskedRow 32 33 := by decide +kernel
lemma masked_low {a b : ℕ} (h : a+b<33) : maskedRow a b=row a := by
  unfold maskedRow
  rw [if_neg (by omega : ¬ (33≤a+b ∧ 3≤a))]
lemma masked_high {a b : ℕ} (h : 33≤a+b) : maskedRow a b=maskedRow a 33 := by
  unfold maskedRow
  by_cases h3 : 3≤a
  · rw [if_pos ⟨h,h3⟩,if_pos ⟨by omega,h3⟩]
  · rw [if_neg (by omega : ¬ (33≤a+b ∧ 3≤a)),if_neg (by omega : ¬ (33≤a+33 ∧ 3≤a))]

lemma prepared_cost {a b : ℕ} (A B : PreparedGroups.PData 40 5) (C : PreparedGroups.GData 40 5)
    (ha : A.group.raw.vals=maskedRow a b) (hb : B.group.raw.vals=maskedRow b a) (hc : C.raw.vals=row (a+b))
    (h : (PackedVec.addCheck A.group.raw B.group.raw C.raw && PreparedGroups.preparedGroupCheck A B C)=true) :
    checkCosts a b=true := by
  simp only [Bool.and_eq_true] at h
  have h₁ := PackedVec.addCheck_implies _ _ _ h.1
  have h₂ := PreparedGroups.preparedGroupCheck_implies _ _ _ h.2
  rw [ha,hb,hc] at h₁ h₂
  simpa only [checkCosts,Bool.and_eq_true] using And.intro h₁ h₂
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_22 : checkCosts 22 22=true := prepared_cost pd0 pd0 gd0 (meq22.trans (masked_high (a:=22) (b:=22) (by decide)).symm) (meq22.trans (masked_high (a:=22) (b:=22) (by decide)).symm) req44 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_23 : checkCosts 22 23=true := prepared_cost pd0 pd1 gd1 (meq22.trans (masked_high (a:=22) (b:=23) (by decide)).symm) (meq23.trans (masked_high (a:=23) (b:=22) (by decide)).symm) req45 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_24 : checkCosts 22 24=true := prepared_cost pd0 pd2 gd2 (meq22.trans (masked_high (a:=22) (b:=24) (by decide)).symm) (meq24.trans (masked_high (a:=24) (b:=22) (by decide)).symm) req46 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_25 : checkCosts 22 25=true := prepared_cost pd0 pd3 gd3 (meq22.trans (masked_high (a:=22) (b:=25) (by decide)).symm) (meq25.trans (masked_high (a:=25) (b:=22) (by decide)).symm) req47 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_26 : checkCosts 22 26=true := prepared_cost pd0 pd4 gd4 (meq22.trans (masked_high (a:=22) (b:=26) (by decide)).symm) (meq26.trans (masked_high (a:=26) (b:=22) (by decide)).symm) req48 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_27 : checkCosts 22 27=true := prepared_cost pd0 pd5 gd5 (meq22.trans (masked_high (a:=22) (b:=27) (by decide)).symm) (meq27.trans (masked_high (a:=27) (b:=22) (by decide)).symm) req49 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_28 : checkCosts 22 28=true := prepared_cost pd0 pd6 gd6 (meq22.trans (masked_high (a:=22) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=22) (by decide)).symm) req50 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_29 : checkCosts 22 29=true := prepared_cost pd0 pd7 gd7 (meq22.trans (masked_high (a:=22) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=22) (by decide)).symm) req51 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_30 : checkCosts 22 30=true := prepared_cost pd0 pd8 gd8 (meq22.trans (masked_high (a:=22) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=22) (by decide)).symm) req52 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_31 : checkCosts 22 31=true := prepared_cost pd0 pd9 gd9 (meq22.trans (masked_high (a:=22) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=22) (by decide)).symm) req53 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb22_32 : checkCosts 22 32=true := prepared_cost pd0 pd10 gd10 (meq22.trans (masked_high (a:=22) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=22) (by decide)).symm) req54 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_23 : checkCosts 23 23=true := prepared_cost pd1 pd1 gd2 (meq23.trans (masked_high (a:=23) (b:=23) (by decide)).symm) (meq23.trans (masked_high (a:=23) (b:=23) (by decide)).symm) req46 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_24 : checkCosts 23 24=true := prepared_cost pd1 pd2 gd3 (meq23.trans (masked_high (a:=23) (b:=24) (by decide)).symm) (meq24.trans (masked_high (a:=24) (b:=23) (by decide)).symm) req47 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_25 : checkCosts 23 25=true := prepared_cost pd1 pd3 gd4 (meq23.trans (masked_high (a:=23) (b:=25) (by decide)).symm) (meq25.trans (masked_high (a:=25) (b:=23) (by decide)).symm) req48 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_26 : checkCosts 23 26=true := prepared_cost pd1 pd4 gd5 (meq23.trans (masked_high (a:=23) (b:=26) (by decide)).symm) (meq26.trans (masked_high (a:=26) (b:=23) (by decide)).symm) req49 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_27 : checkCosts 23 27=true := prepared_cost pd1 pd5 gd6 (meq23.trans (masked_high (a:=23) (b:=27) (by decide)).symm) (meq27.trans (masked_high (a:=27) (b:=23) (by decide)).symm) req50 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_28 : checkCosts 23 28=true := prepared_cost pd1 pd6 gd7 (meq23.trans (masked_high (a:=23) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=23) (by decide)).symm) req51 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_29 : checkCosts 23 29=true := prepared_cost pd1 pd7 gd8 (meq23.trans (masked_high (a:=23) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=23) (by decide)).symm) req52 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_30 : checkCosts 23 30=true := prepared_cost pd1 pd8 gd9 (meq23.trans (masked_high (a:=23) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=23) (by decide)).symm) req53 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_31 : checkCosts 23 31=true := prepared_cost pd1 pd9 gd10 (meq23.trans (masked_high (a:=23) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=23) (by decide)).symm) req54 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb23_32 : checkCosts 23 32=true := prepared_cost pd1 pd10 gd11 (meq23.trans (masked_high (a:=23) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=23) (by decide)).symm) req55 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_24 : checkCosts 24 24=true := prepared_cost pd2 pd2 gd4 (meq24.trans (masked_high (a:=24) (b:=24) (by decide)).symm) (meq24.trans (masked_high (a:=24) (b:=24) (by decide)).symm) req48 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_25 : checkCosts 24 25=true := prepared_cost pd2 pd3 gd5 (meq24.trans (masked_high (a:=24) (b:=25) (by decide)).symm) (meq25.trans (masked_high (a:=25) (b:=24) (by decide)).symm) req49 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_26 : checkCosts 24 26=true := prepared_cost pd2 pd4 gd6 (meq24.trans (masked_high (a:=24) (b:=26) (by decide)).symm) (meq26.trans (masked_high (a:=26) (b:=24) (by decide)).symm) req50 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_27 : checkCosts 24 27=true := prepared_cost pd2 pd5 gd7 (meq24.trans (masked_high (a:=24) (b:=27) (by decide)).symm) (meq27.trans (masked_high (a:=27) (b:=24) (by decide)).symm) req51 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_28 : checkCosts 24 28=true := prepared_cost pd2 pd6 gd8 (meq24.trans (masked_high (a:=24) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=24) (by decide)).symm) req52 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_29 : checkCosts 24 29=true := prepared_cost pd2 pd7 gd9 (meq24.trans (masked_high (a:=24) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=24) (by decide)).symm) req53 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_30 : checkCosts 24 30=true := prepared_cost pd2 pd8 gd10 (meq24.trans (masked_high (a:=24) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=24) (by decide)).symm) req54 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_31 : checkCosts 24 31=true := prepared_cost pd2 pd9 gd11 (meq24.trans (masked_high (a:=24) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=24) (by decide)).symm) req55 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb24_32 : checkCosts 24 32=true := prepared_cost pd2 pd10 gd12 (meq24.trans (masked_high (a:=24) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=24) (by decide)).symm) req56 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_25 : checkCosts 25 25=true := prepared_cost pd3 pd3 gd6 (meq25.trans (masked_high (a:=25) (b:=25) (by decide)).symm) (meq25.trans (masked_high (a:=25) (b:=25) (by decide)).symm) req50 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_26 : checkCosts 25 26=true := prepared_cost pd3 pd4 gd7 (meq25.trans (masked_high (a:=25) (b:=26) (by decide)).symm) (meq26.trans (masked_high (a:=26) (b:=25) (by decide)).symm) req51 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_27 : checkCosts 25 27=true := prepared_cost pd3 pd5 gd8 (meq25.trans (masked_high (a:=25) (b:=27) (by decide)).symm) (meq27.trans (masked_high (a:=27) (b:=25) (by decide)).symm) req52 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_28 : checkCosts 25 28=true := prepared_cost pd3 pd6 gd9 (meq25.trans (masked_high (a:=25) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=25) (by decide)).symm) req53 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_29 : checkCosts 25 29=true := prepared_cost pd3 pd7 gd10 (meq25.trans (masked_high (a:=25) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=25) (by decide)).symm) req54 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_30 : checkCosts 25 30=true := prepared_cost pd3 pd8 gd11 (meq25.trans (masked_high (a:=25) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=25) (by decide)).symm) req55 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_31 : checkCosts 25 31=true := prepared_cost pd3 pd9 gd12 (meq25.trans (masked_high (a:=25) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=25) (by decide)).symm) req56 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb25_32 : checkCosts 25 32=true := prepared_cost pd3 pd10 gd13 (meq25.trans (masked_high (a:=25) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=25) (by decide)).symm) req57 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_26 : checkCosts 26 26=true := prepared_cost pd4 pd4 gd8 (meq26.trans (masked_high (a:=26) (b:=26) (by decide)).symm) (meq26.trans (masked_high (a:=26) (b:=26) (by decide)).symm) req52 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_27 : checkCosts 26 27=true := prepared_cost pd4 pd5 gd9 (meq26.trans (masked_high (a:=26) (b:=27) (by decide)).symm) (meq27.trans (masked_high (a:=27) (b:=26) (by decide)).symm) req53 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_28 : checkCosts 26 28=true := prepared_cost pd4 pd6 gd10 (meq26.trans (masked_high (a:=26) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=26) (by decide)).symm) req54 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_29 : checkCosts 26 29=true := prepared_cost pd4 pd7 gd11 (meq26.trans (masked_high (a:=26) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=26) (by decide)).symm) req55 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_30 : checkCosts 26 30=true := prepared_cost pd4 pd8 gd12 (meq26.trans (masked_high (a:=26) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=26) (by decide)).symm) req56 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_31 : checkCosts 26 31=true := prepared_cost pd4 pd9 gd13 (meq26.trans (masked_high (a:=26) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=26) (by decide)).symm) req57 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb26_32 : checkCosts 26 32=true := prepared_cost pd4 pd10 gd14 (meq26.trans (masked_high (a:=26) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=26) (by decide)).symm) req58 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb27_27 : checkCosts 27 27=true := prepared_cost pd5 pd5 gd10 (meq27.trans (masked_high (a:=27) (b:=27) (by decide)).symm) (meq27.trans (masked_high (a:=27) (b:=27) (by decide)).symm) req54 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb27_28 : checkCosts 27 28=true := prepared_cost pd5 pd6 gd11 (meq27.trans (masked_high (a:=27) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=27) (by decide)).symm) req55 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb27_29 : checkCosts 27 29=true := prepared_cost pd5 pd7 gd12 (meq27.trans (masked_high (a:=27) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=27) (by decide)).symm) req56 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb27_30 : checkCosts 27 30=true := prepared_cost pd5 pd8 gd13 (meq27.trans (masked_high (a:=27) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=27) (by decide)).symm) req57 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb27_31 : checkCosts 27 31=true := prepared_cost pd5 pd9 gd14 (meq27.trans (masked_high (a:=27) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=27) (by decide)).symm) req58 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb27_32 : checkCosts 27 32=true := prepared_cost pd5 pd10 gd15 (meq27.trans (masked_high (a:=27) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=27) (by decide)).symm) req59 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb28_28 : checkCosts 28 28=true := prepared_cost pd6 pd6 gd12 (meq28.trans (masked_high (a:=28) (b:=28) (by decide)).symm) (meq28.trans (masked_high (a:=28) (b:=28) (by decide)).symm) req56 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb28_29 : checkCosts 28 29=true := prepared_cost pd6 pd7 gd13 (meq28.trans (masked_high (a:=28) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=28) (by decide)).symm) req57 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb28_30 : checkCosts 28 30=true := prepared_cost pd6 pd8 gd14 (meq28.trans (masked_high (a:=28) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=28) (by decide)).symm) req58 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb28_31 : checkCosts 28 31=true := prepared_cost pd6 pd9 gd15 (meq28.trans (masked_high (a:=28) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=28) (by decide)).symm) req59 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb28_32 : checkCosts 28 32=true := prepared_cost pd6 pd10 gd16 (meq28.trans (masked_high (a:=28) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=28) (by decide)).symm) req60 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_29 : checkCosts 29 29=true := prepared_cost pd7 pd7 gd14 (meq29.trans (masked_high (a:=29) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=29) (by decide)).symm) req58 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_30 : checkCosts 29 30=true := prepared_cost pd7 pd8 gd15 (meq29.trans (masked_high (a:=29) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=29) (by decide)).symm) req59 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_31 : checkCosts 29 31=true := prepared_cost pd7 pd9 gd16 (meq29.trans (masked_high (a:=29) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=29) (by decide)).symm) req60 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_32 : checkCosts 29 32=true := prepared_cost pd7 pd10 gd17 (meq29.trans (masked_high (a:=29) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=29) (by decide)).symm) req61 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb30_30 : checkCosts 30 30=true := prepared_cost pd8 pd8 gd16 (meq30.trans (masked_high (a:=30) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=30) (by decide)).symm) req60 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb30_31 : checkCosts 30 31=true := prepared_cost pd8 pd9 gd17 (meq30.trans (masked_high (a:=30) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=30) (by decide)).symm) req61 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb30_32 : checkCosts 30 32=true := prepared_cost pd8 pd10 gd18 (meq30.trans (masked_high (a:=30) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=30) (by decide)).symm) req62 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb31_31 : checkCosts 31 31=true := prepared_cost pd9 pd9 gd18 (meq31.trans (masked_high (a:=31) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=31) (by decide)).symm) req62 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb31_32 : checkCosts 31 32=true := prepared_cost pd9 pd10 gd19 (meq31.trans (masked_high (a:=31) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=31) (by decide)).symm) req63 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb32_32 : checkCosts 32 32=true := prepared_cost pd10 pd10 gd20 (meq32.trans (masked_high (a:=32) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=32) (by decide)).symm) req64 (by decide +kernel)

lemma chunkCosts : ∀ a b, 22≤a → a≤32 → a≤b → b≤32 → checkCosts a b=true := by
  intro a b h1 h2 ha hb
  interval_cases a
  · interval_cases b
    · exact cb22_22
    · exact cb22_23
    · exact cb22_24
    · exact cb22_25
    · exact cb22_26
    · exact cb22_27
    · exact cb22_28
    · exact cb22_29
    · exact cb22_30
    · exact cb22_31
    · exact cb22_32
  · interval_cases b
    · exact cb23_23
    · exact cb23_24
    · exact cb23_25
    · exact cb23_26
    · exact cb23_27
    · exact cb23_28
    · exact cb23_29
    · exact cb23_30
    · exact cb23_31
    · exact cb23_32
  · interval_cases b
    · exact cb24_24
    · exact cb24_25
    · exact cb24_26
    · exact cb24_27
    · exact cb24_28
    · exact cb24_29
    · exact cb24_30
    · exact cb24_31
    · exact cb24_32
  · interval_cases b
    · exact cb25_25
    · exact cb25_26
    · exact cb25_27
    · exact cb25_28
    · exact cb25_29
    · exact cb25_30
    · exact cb25_31
    · exact cb25_32
  · interval_cases b
    · exact cb26_26
    · exact cb26_27
    · exact cb26_28
    · exact cb26_29
    · exact cb26_30
    · exact cb26_31
    · exact cb26_32
  · interval_cases b
    · exact cb27_27
    · exact cb27_28
    · exact cb27_29
    · exact cb27_30
    · exact cb27_31
    · exact cb27_32
  · interval_cases b
    · exact cb28_28
    · exact cb28_29
    · exact cb28_30
    · exact cb28_31
    · exact cb28_32
  · interval_cases b
    · exact cb29_29
    · exact cb29_30
    · exact cb29_31
    · exact cb29_32
  · interval_cases b
    · exact cb30_30
    · exact cb30_31
    · exact cb30_32
  · interval_cases b
    · exact cb31_31
    · exact cb31_32
  · interval_cases b
    · exact cb32_32
end PackedPeriodic

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro a b r s hlo hhi hab hb hr hs ha hs' hd hd'
  exact PackedPeriodic.checkCosts_sound (PackedPeriodic.chunkCosts a b hlo hhi hab hb) hr hs ha hs' hd hd'
