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


def v0 : PackedVec.Vec 40 := PackedVec.make 40 [1549681956, 1162281150, 1033160670, 1162320516, 1033200036, 861032835, 1033239402, 904118922, 1033278768, 1162438614, 861131250, 631568421, 1033357500, 817986114, 803814354, 861229665, 918644976, 732128868, 1033475598, 818261676, 861328080, 904394484, 648968193, 665285400, 1033593696, 717937425, 819659169, 1162792908, 804089916, 725613795, 861524910, 764448354, 918959904, 725633478, 651153006, 725653161, 1033829892, 708607683, 727759242, 821332224, 766062360, 589112190, 859969953, 725712210, 632217960, 923998752, 734569560, 818812800, 919274832, 704060910, 718429500, 732798090, 747166680, 728959905, 1034184186, 790272450, 804641040, 819009630, 680323212, 725810625, 862115400, 646921161, 718665696, 905221170, 919589760, 683059149, 967458816, 685283328, 651822228, 733152384, 680559408, 604720809, 1034538480, 699750333, 709335954, 725909040, 728507196, 680953068, 826371072, 732325698, 766849680, 1163855790, 786020922, 725613795, 805192164, 725633478, 680874336, 725613795, 714394485, 725633478, 929667456, 726027138, 671426496, 764448354, 726184602, 859969953, 920219616, 725653161, 625624155, 838968192, 646370037, 645090642, 714670047, 647728164, 727129386, 735671808, 638221275, 726735726, 1035247068, 714807828, 702230391, 820072512, 715004658, 725672844, 729255150, 628832484, 716658030, 831409920, 681504192, 705438720, 767637000, 638516520, 647570700, 726223968, 635898681, 652963842, 859969953, 667332432, 817139745, 725712210, 624344760, 739037601, 652963842, 727857657, 681819120, 1088391168, 806215680, 715358952, 734569560, 705832380, 672371280, 818812800, 648239922, 635406606, 921164400, 725751576, 701187192, 705989844, 710792496, 658199520, 739037601, 629541072, 730003104, 906992640, 681661656, 726440481, 749213712, 646744014, 648338337, 728959905, 768424320, 645011910, 1088391168, 816313059, 816332742, 816352425, 816372108, 680283846, 816411474, 645031593, 816450840, 821253492, 725613795, 725633478, 816529572, 821332224, 634934214, 725810625, 816608304, 725751576, 864477360, 647964360, 682763904, 745749504, 730632960, 730081836, 816765768, 725909040, 826371072, 926833104, 697270275, 697289958, 922109184, 716461200, 816923232, 726066504, 645405570, 735671808, 967458816, 637059978, 639047961, 831409920, 680520042, 726223968, 658199520, 717209154, 647649432, 821962080, 728585928, 725889357, 817238160, 625939083, 635524704, 735986736, 683393760, 631174761, 1037372832, 702584685, 696561687, 752481090, 702958662, 640780065, 726440481, 745749504, 715732929, 793618560, 817553088, 688649121, 731499012, 645189057, 607181184, 682350561, 655050240, 647236089, 846526464, 752481090, 658416033, 774722880, 645602400, 682350561, 846526464, 640878480, 680775921]
def v1 : PackedVec.Vec 40 := PackedVec.make 40 [1162281150, 1033160670, 1033200036, 1033278768, 918644976, 918959904, 919589760, 817139745, 817986114, 819659169, 747166680, 727129386, 728585928, 725633478, 647728164, 647649432, 645031593, 859969953, 697270275, 715358952, 764448354, 718665696, 635898681, 861032835, 861131250, 861328080, 766062360, 766849680, 768424320, 680953068, 681661656, 683059149, 624344760, 732128868, 651153006, 651822228, 806215680, 725613795, 680323212, 716658030, 655050240, 640780065, 637059978, 726440481, 685283328, 681819120, 717937425, 718429500, 646370037, 639047961, 646744014, 604720809, 648239922, 589112190, 786020922, 816332742, 725633478, 816450840, 725653161, 816923232, 725751576, 818812800, 726184602, 826371072, 727857657, 665285400, 734569560, 671426496, 730632960, 652963842, 904118922, 803814354, 804089916, 804641040, 715004658, 715732929, 717209154, 680283846, 726027138, 682763904, 638516520, 680775921, 640878480, 682350561, 752481090, 688649121, 625939083, 725751576, 628832484, 607181184, 702584685, 697289958, 705832380, 725653161, 680559408, 672371280, 708607683, 709335954, 710792496, 728959905, 638221275, 635524704, 647964360, 705438720, 645602400, 647236089, 745749504, 726223968, 816313059, 725613795, 816372108, 725633478, 816608304, 725672844, 817553088, 725889357, 821332224, 726735726, 683393760, 730081836, 667332432, 631568421, 648968193, 632217960, 714394485, 634934214, 714807828, 696561687, 716461200, 635406606, 725712210, 680874336, 725613795, 645090642, 680520042, 645011910, 732325698, 648338337, 699750333, 701187192, 704060910, 625624155, 645405570, 658199520, 790272450, 702230391, 702958662, 735671808, 629541072, 725810625, 681504192, 658416033, 645189057, 631174761, 725909040, 739037601, 818261676, 727759242, 728507196, 730003104, 646921161, 647570700]
def v2 : PackedVec.Vec 40 := PackedVec.make 40 [1162320516, 1033239402, 1033357500, 1033593696, 919274832, 920219616, 922109184, 818812800, 821332224, 826371072, 749213712, 733152384, 734569560, 725633478, 967458816, 652963842, 904394484, 859969953, 805192164, 816411474, 764448354, 816765768, 725712210, 861229665, 861524910, 862115400, 767637000, 846526464, 774722880, 682350561, 752481090, 726066504, 705989844, 732798090, 714670047, 658199520, 816352425, 725613795, 816529572, 735671808, 817238160, 725810625, 820072512, 726440481, 831409920, 728959905, 725909040, 739037601, 819009630, 729255150, 731499012, 735986736, 745749504, 726223968]
def v3 : PackedVec.Vec 40 := PackedVec.make 40 [1162438614, 1033475598, 1033829892, 1034538480, 921164400, 923998752, 929667456, 864477360, 831409920, 846526464, 793618560, 821962080, 821253492, 838968192, 967458816, 906992640, 905221170, 859969953]
def v4 : PackedVec.Vec 40 := PackedVec.make 40 [1162792908, 1034184186, 1035247068, 1037372832, 926833104, 1088391168]
def v5 : PackedVec.Vec 40 := PackedVec.make 40 [1163855790, 1088391168]
def v6 : PackedVec.Vec 40 := PackedVec.make 40 [2324522934, 1549701639, 1549721322, 1549741005, 1549760688, 1291500045, 1549800054, 1205445969, 1377652536, 1549859103, 1291598460, 973442448, 1549918152, 1229478912, 1205583750, 1291696875, 1377810000, 976060287, 1550036250, 1090890909, 1148306220, 1289945088, 947460888, 1101854340, 1377967464, 1076660100, 1119726504, 1550213397, 1205859312, 952381638, 1291992120, 1048080384, 1378124928, 1095949440, 976394898, 1005112395, 1550390544, 1062547389, 1091264886, 1239556608, 1148699880, 981315648, 1206134874, 955294722, 861800472, 1383163776, 970489998, 1089257220, 1378439856, 938426391, 957577950, 976729509, 1090674396, 945807516, 1550744838, 1053335745, 1072487304, 1091638863, 1074967362, 980921988, 1149093540, 971356050, 953838180, 1289945088, 1225699776, 933958350, 979426080, 967478499, 977064120, 1101854340, 1005801300, 972340200, 1378912248, 1048907070, 1063275660, 1108546560, 1092012840, 1022492484, 1120750020, 972497664, 1149487200, 1632586752, 1178224380, 1049103900, 1206961560, 1048041018, 1020465135, 1058748570, 952401321, 1058787936, 1293173100, 1020563550, 977536512, 1077998544, 967695012, 952460370, 1379384640, 1020681648, 968088672, 1451188224, 958562100, 1020760380, 987299280, 971474148, 1092878892, 1020839112, 947736450, 967852476, 1551807720, 1044832689, 1054418310, 1089650880, 1073589552, 1020996576, 1092760794, 867980934, 967498182, 1269789696, 987614208, 861761106, 1150274520, 1021154040, 973363716, 981315648, 1019264472, 895261572, 1209323520, 911204802, 1226959488, 1021311504, 968718528, 850659894, 978323832, 968246136, 968600430, 1394501184, 1088410851, 1146652848, 1088450217, 1088469900, 967537548, 1231998336, 862351596, 1088548632, 1380329424, 1021626432, 932068782, 1088627364, 1093430016, 868650156, 971946540, 1088706096, 970371900, 1118624256, 1024578882, 954861696, 1095122754, 907071372, 1026665280, 1088863560, 1021429602, 1098468864, 1552870602, 1088410851, 1088430534, 1088410851, 1088430534, 1089021024, 1146652848, 1289945088, 1088469900, 1093882725, 967616280, 969505848, 1103507712, 1090083906, 893096442, 1022256288, 1088509266, 918211950, 1247114880, 969722361, 907071372, 1089335952, 979426080, 968994090, 1088548632, 1108546560, 1091776644, 1385998128, 936418725, 930769704, 1228219200, 953090226, 1088627364, 955649016, 941319792, 936320310, 1103980104, 1089650880, 970096338, 1093430016, 967498182, 862981452, 1209323520, 953365788, 967537548, 1128701952, 998951616, 1022886144, 1088706096, 1003321242, 971946540, 1118624256, 1095122754, 877901166, 1381746600, 1042175484, 1046978136, 1051780788, 1056583440, 955570284, 1066188744, 975332016, 1075794048, 1108546560, 1088824194, 909826992, 1095004656, 946752300, 967695012, 1128701952, 961160256, 940611204, 1162084320, 1032963840, 967773744, 1023516000, 970844292, 1128701952, 1152636480, 1023516000, 910378116]
def v7 : PackedVec.Vec 40 := PackedVec.make 40 [1549701639, 1549721322, 1549760688, 1377652536, 1377810000, 1378124928, 1225699776, 1226959488, 1229478912, 1119726504, 1090674396, 1092878892, 998951616, 969505848, 971474148, 967537548, 1289945088, 952460370, 936418725, 1146652848, 1048080384, 953838180, 1019264472, 1291500045, 1291598460, 1148306220, 1148699880, 1149487200, 1021429602, 1022492484, 1024578882, 933958350, 968718528, 976060287, 976394898, 977064120, 1088410851, 952381638, 1074967362, 967498182, 961160256, 955570284, 1089650880, 954861696, 967478499, 968600430, 1076660100, 957577950, 958562100, 970096338, 907071372, 972340200, 862351596, 981315648, 1178224380, 1088430534, 1048041018, 1088469900, 1020681648, 1088627364, 1021626432, 1089257220, 967695012, 1091776644, 968246136, 1101854340, 970489998, 977536512, 979426080, 895261572, 1205445969, 1205583750, 1205859312, 1072487304, 1073589552, 1075794048, 953365788, 1089021024, 1020563550, 907071372, 1021154040, 910378116, 1023516000, 1128701952, 1032963840, 909826992, 1003321242, 918211950, 867980934, 967695012, 1042175484, 930769704, 1088469900, 1005112395, 1005801300, 967537548, 1062547389, 1063275660, 1093430016, 945807516, 947736450, 971946540, 969722361, 861761106, 970844292, 940611204, 975332016, 862981452, 1088410851, 1049103900, 1088430534, 1058787936, 1088509266, 1020996576, 1088824194, 1022886144, 1090083906, 967852476, 1095122754, 968994090, 911204802, 973442448, 947460888, 861800472, 952401321, 893096442, 1044832689, 1046978136, 953090226, 1088548632, 955294722, 1020465135, 967616280, 1020760380, 967498182, 1098468864, 972497664, 1026665280, 1048907070, 932068782, 938426391, 968088672, 941319792, 868650156, 1053335745, 1054418310, 1056583440, 936320310, 1088706096, 980921988, 987614208, 967773744, 946752300, 877901166, 1108546560, 850659894, 1090890909, 1091264886, 1092012840, 970371900, 971356050, 973363716]
def v8 : PackedVec.Vec 40 := PackedVec.make 40 [1549741005, 1549800054, 1549918152, 1377967464, 1378439856, 1379384640, 1228219200, 1231998336, 1239556608, 1120750020, 1095122754, 1101854340, 1088450217, 1095949440, 979426080, 978323832, 1289945088, 1206134874, 1206961560, 1146652848, 1077998544, 1088548632, 1021311504, 1291696875, 1291992120, 1149093540, 1150274520, 1152636480, 1023516000, 1128701952, 1051780788, 955649016, 1088627364, 976729509, 987299280, 1209323520, 1088410851, 1058748570, 1103507712, 1020839112, 1088706096, 1022256288, 1089650880, 1066188744, 1093430016, 1088863560, 1108546560, 971946540, 1091638863, 1092760794, 1095004656, 1118624256, 1089335952, 981315648]
def v9 : PackedVec.Vec 40 := PackedVec.make 40 [1549859103, 1550036250, 1550390544, 1378912248, 1380329424, 1383163776, 1293173100, 1247114880, 1269789696, 1162084320, 1108546560, 1128701952, 1093882725, 1451188224, 1103980104, 1118624256, 1289945088, 1209323520]
def v10 : PackedVec.Vec 40 := PackedVec.make 40 [1550213397, 1550744838, 1551807720, 1381746600, 1385998128, 1394501184]
def v11 : PackedVec.Vec 40 := PackedVec.make 40 [1632586752, 1552870602]
def v12 : PackedVec.Vec 40 := PackedVec.make 40 [3486784401, 2324581983, 2324641032, 2324700081, 2066478804, 1937397690, 2324877228, 1808375625, 2066715000, 2325054375, 1722459330, 1421191332, 2066951196, 1679589756, 1808788968, 1937988180, 2067187392, 1464592347, 2325585816, 1636897329, 1723049820, 1809202311, 1292700708, 1455734997, 2067659784, 1436366925, 1636011594, 2326117257, 1608730956, 1612451043, 1723640310, 1430757270, 1838549664, 1469139120, 1465596180, 1508701950, 2068368372, 1594913490, 1638019260, 1681125030, 1724230800, 1451660616, 1810442340, 1270852578, 1322697600, 1939759650, 1466304768, 1451542518, 2069076960, 1452133008, 1437843150, 1480948920, 1639318338, 1421604675, 2327711580, 1581627465, 1610384328, 1639141191, 1451247273, 1481421312, 1725411780, 1460045574, 1528896708, 1813985280, 1840439232, 1453077792, 1467485748, 1452900645, 1302325695, 1510709616, 1451306322, 1293527394, 2070494136, 1398103173, 1640145024, 1457919810, 1455557850, 1536868323, 1642684131, 1539997920, 1532144403, 2329305903, 1632645801, 1632645801, 1719979272, 1632704850, 1451424420, 1655261568, 1339644663, 1632763899, 1870672320, 1360607058, 1469139120, 1632822948, 1637664966, 1368755820, 1842328800, 1632941046, 1411979688, 1655970156, 1455144507, 1451247273, 1813985280, 1451306322, 1498427424, 1633059144, 1457919810, 1642684131, 2072619900, 1570467204, 1584875160, 1599283116, 1613691072, 1633236291, 1642506984, 1451542518, 1441740384, 1743126480, 1451660616, 1456266438, 1728954720, 1365567174, 1293881688, 1491518691, 1437370758, 1461285603, 1815402456, 1460163672, 1844218368, 1633531536, 1413869256, 1451837763, 1934917632, 1652781510, 1370586339, 1945074060, 1428572457, 1572120576, 1643924160, 1428749604, 1361138499, 1859334912, 1471973472, 1432942083, 2074745664, 1633885830, 1399520349, 1452133008, 1418711274, 1429340094, 1587237120, 1471382982, 1457034075, 1934917632, 1400937525, 1274159322, 1652781510, 1458510300, 1464651396, 1662819840, 1533738726, 1458746496, 2448880128, 1573655850, 1572061527, 1588122855, 1588181904, 1530845325, 1616997816, 1428690555, 1531022472, 2176782336, 1531140570, 1457211222, 1531258668, 1451778714, 1428808653, 1634476320, 1531494864, 1301971401, 1904684544, 1292641659, 1531731060, 1471973472, 1342892358, 1366807203, 1531967256, 1275989841, 1452369204, 2091751776, 1719979272, 1632704850, 1847997504, 1632822948, 1532439648, 1632941046, 1302975234, 1633059144, 1677936384, 1432292544, 1360607058, 1633295340, 1647703296, 1491518691, 1429340094, 1633531536, 1934917632, 1633649634, 1454258772, 1635125859, 1533384432, 1377317925, 1332617832, 1634003928, 1453491135, 1662819840, 2078997192, 1396154556, 1429635339, 1433473524, 1404480465, 1634476320, 1640145024, 1294472178, 1430048682, 1693052928, 1534329216, 1504981863, 1677936384, 1316851749, 1362378528, 1549445760, 1433355426, 1462998024, 1662819840, 1364740488, 1420128450, 1693052928, 1410916806, 1549445760, 1535274000, 1693052928, 1535274000]
def v13 : PackedVec.Vec 40 := PackedVec.make 40 [2324581983, 2324641032, 2066478804, 2066715000, 2067187392, 1838549664, 1840439232, 1844218368, 1679589756, 1636011594, 1639318338, 1498427424, 1454258772, 1457211222, 1451306322, 1934917632, 1428690555, 1368755820, 1719979272, 1572120576, 1430757270, 1528896708, 1437370758, 1937397690, 1722459330, 1723049820, 1724230800, 1532144403, 1533738726, 1536868323, 1400937525, 1453077792, 1413869256, 1464592347, 1465596180, 1302325695, 1428572457, 1612451043, 1451247273, 1441740384, 1433355426, 1634476320, 1432292544, 1274159322, 1452900645, 1370586339, 1436366925, 1437843150, 1455144507, 1360607058, 1458510300, 1293527394, 1471973472, 1451660616, 1632645801, 1572061527, 1632704850, 1531022472, 1632941046, 1532439648, 1633885830, 1451542518, 1637664966, 1452369204, 1652781510, 1455734997, 1466304768, 1469139120, 1342892358, 1461285603, 1808375625, 1808788968, 1608730956, 1610384328, 1613691072, 1430048682, 1633531536, 1530845325, 1360607058, 1531731060, 1365567174, 1535274000, 1693052928, 1549445760, 1364740488, 1504981863, 1377317925, 1301971401, 1451542518, 1362378528, 1396154556, 1632704850, 1428749604, 1508701950, 1451306322, 1361138499, 1594913490, 1640145024, 1418711274, 1421604675, 1457919810, 1332617832, 1292641659, 1456266438, 1410916806, 1462998024, 1294472178, 1491518691, 1573655850, 1632645801, 1588181904, 1632763899, 1531494864, 1633236291, 1534329216, 1635125859, 1451778714, 1642684131, 1453491135, 1366807203, 1460163672, 1421191332, 1292700708, 1322697600, 1339644663, 1428808653, 1570467204, 1429635339, 1632822948, 1432942083, 1270852578, 1451424420, 1531140570, 1451247273, 1647703296, 1458746496, 1539997920, 1464651396, 1398103173, 1399520349, 1452133008, 1411979688, 1302975234, 1429340094, 1581627465, 1584875160, 1404480465, 1633059144, 1471382982, 1481421312, 1451660616, 1420128450, 1316851749, 1662819840, 1275989841, 1451837763, 1636897329, 1638019260, 1455557850, 1457034075, 1460045574, 1293881688]
def v14 : PackedVec.Vec 40 := PackedVec.make 40 [2324700081, 2324877228, 2066951196, 2067659784, 2069076960, 1842328800, 1847997504, 1859334912, 1681125030, 1642684131, 1652781510, 1510709616, 1643924160, 1469139120, 1467485748, 1934917632, 1809202311, 1810442340, 1719979272, 1616997816, 1632822948, 1531967256, 1633531536, 1937988180, 1723640310, 1725411780, 1728954720, 1535274000, 1693052928, 1549445760, 1433473524, 1632941046, 1452133008, 1480948920, 1813985280, 1429340094, 1588122855, 1655261568, 1531258668, 1633059144, 1533384432, 1634476320, 1599283116, 1640145024, 1633295340, 1662819840, 1457919810, 1587237120, 1639141191, 1642506984, 1677936384, 1634003928, 1471973472, 1491518691]
def v15 : PackedVec.Vec 40 := PackedVec.make 40 [2325054375, 2325585816, 2068368372, 2070494136, 2074745664, 1939759650, 1870672320, 1904684544, 1743126480, 1662819840, 1693052928, 1633649634, 2176782336, 1655970156, 1677936384, 1934917632, 1813985280, 1815402456]
def v16 : PackedVec.Vec 40 := PackedVec.make 40 [2326117257, 2327711580, 2072619900, 2078997192, 2091751776, 1945074060]
def v17 : PackedVec.Vec 40 := PackedVec.make 40 [2329305903, 2448880128]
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
def v42 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16541, 0, 18487, 19460, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18256, 0, 24576, 16558, 17288, 0, 18019, 18506, 0, 19480, 14378, 0, 17296, 16568, 0, 17056, 17300, 0, 15844, 15602, 17304, 16576, 0, 0, 17794, 0, 0, 18040, 17312, 19500, 15856, 0, 0, 0, 15860, 0, 17320, 20480, 0, 0, 0, 0, 0, 18056, 0, 18544, 0, 0, 0, 19520, 0, 20737, 20738, 20739, 20740, 0, 20742, 0, 20744, 0, 17344, 18560, 20748, 20992, 0, 0, 20752, 16136, 20754, 0, 0, 0, 16384, 17600, 20760, 16144, 17360, 0, 0, 0, 0, 0, 20768, 0, 0, 0, 20772, 16156, 0, 21504, 0, 16160, 17376, 0, 14705, 21024, 0, 0, 20784, 0, 0, 0, 0, 0, 0, 17875, 17876, 0, 16420, 0, 0, 0, 18368, 0, 20800, 16184, 0, 15700, 0, 17160, 0, 15704, 0, 0, 17408, 0, 0, 0, 0, 15712, 0, 0, 0, 0, 0, 0, 0, 0, 18151, 0, 21312, 0, 0, 0, 0, 18158, 20832, 0, 0, 0, 17920, 0, 18165, 0, 16952, 0, 17440, 0, 27648, 18172, 17930, 0, 15988, 18176, 0, 16720, 0, 23040, 0, 15752, 0, 0, 0, 0, 16000, 14300, 0, 18433, 20864, 0, 18436, 16250, 18438, 14308, 18440, 0, 0, 18200, 18444, 18688, 13829, 21120, 18448, 0, 0, 16021, 0, 18696, 0, 0, 18456, 0, 18944, 20160, 0, 0, 0, 0, 18464, 19680, 0, 0]
def v43 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16576, 17600, 18433, 0, 16384, 14300, 18151, 0, 18172, 17876, 18256, 0, 0, 0, 0, 19460, 19480, 19520, 15712, 0, 0, 15860, 0, 16541, 16558, 20480, 17875, 0, 18040, 0, 0, 13829, 0, 17408, 17320, 0, 0, 15602, 0, 15752, 0, 0, 0, 14378, 20737, 0, 20740, 0, 20752, 18176, 20800, 17300, 20992, 0, 0, 0, 17056, 18560, 0, 14705, 0, 0, 0, 0, 0, 0, 16000, 0, 17344, 0, 0, 0, 0, 18464, 0, 0, 18436, 0, 0, 0, 0, 17930, 16420, 17288, 0, 0, 18019, 18056, 15700, 0, 16144, 16250, 17920, 0, 0, 18944, 18448, 0, 0, 20738, 0, 20744, 0, 20768, 16021, 20864, 0, 17360, 14308, 16952, 0, 0, 0, 16568, 0, 18158, 0, 18200, 15988, 18368, 17296, 0, 0, 0, 0, 0, 0, 0, 0, 16184, 15844, 16136, 16720, 0, 17794, 0, 18688, 0, 0, 17312, 16156, 0, 0, 18440, 17440, 0, 18487, 18506, 18544, 15704, 15856, 16160]
def v44 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24576, 0, 0, 0, 0, 20739, 0, 20748, 0, 20784, 0, 0, 19500, 21504, 19680, 0, 18456, 18444, 0, 0, 17304, 0, 0, 0, 20742, 0, 20760, 0, 20832, 0, 21120, 0, 0, 0, 17160, 0, 0, 18696, 18438, 18165, 17376]
def v45 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 20772, 20160, 0, 0, 21312, 20754, 23040, 0, 0, 21024]
def v46 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 27648, 0]
def v47 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0]
def v48 : PackedVec.Vec 40 := PackedVec.make 40 []
def v49 : PackedVec.Vec 40 := PackedVec.make 40 [20737, 20738, 20740, 20744, 20752, 20768, 20800, 20864, 20992, 17360, 16576, 17600, 18433, 18560, 16384, 16568, 18151, 18158, 18172, 18200, 18256, 18368, 17296, 0, 17344, 19460, 19480, 19520, 15712, 18464, 0, 16184, 18436, 16541, 16720, 20480, 17875, 17930, 18688, 17288, 0, 17312, 18019, 18056, 17320, 18440, 17440, 16250, 18487, 18506, 18544, 18944, 18448, 16160]
def v50 : PackedVec.Vec 40 := PackedVec.make 40 [20737, 20738, 20740, 20744, 20752, 20768, 20800, 20864, 20992, 19520, 17440, 18464, 18487, 18560, 18544, 18944, 18448, 20480]
def v51 : PackedVec.Vec 40 := PackedVec.make 40 [20800, 20864, 20992, 20744, 20752, 20768]
def v52 : PackedVec.Vec 40 := PackedVec.make 40 [20992, 20864]
def v53 : PackedVec.Vec 40 := PackedVec.make 40 [20739, 20742, 20748, 20760, 20784, 20832, 0, 21120, 21504, 19680, 0, 18456, 18444, 24576, 18696, 18438, 18165, 17376]
def v54 : PackedVec.Vec 40 := PackedVec.make 40 [20739, 24576, 21504, 20760, 20784, 20832]
def v55 : PackedVec.Vec 40 := PackedVec.make 40 [21504, 24576]
def v56 : PackedVec.Vec 40 := PackedVec.make 40 [21312, 20754, 23040, 20160, 0, 21024]
def v57 : PackedVec.Vec 40 := PackedVec.make 40 [23040, 21024]
def v58 : PackedVec.Vec 40 := PackedVec.make 40 [27648, 0]
def v59 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24325, 27706, 0, 27244, 27307, 0, 24230, 31136, 24880, 0, 0, 0, 0, 0, 0, 0, 24584, 0, 21522, 22400, 0, 0, 0, 0, 24592, 24350, 25080, 27762, 0, 0, 26785, 27272, 0, 0, 25088, 0, 24726, 25892, 0, 31168, 24608, 24852, 24605, 22055, 25584, 24578, 0, 0, 0, 27776, 0, 24650, 26027, 0, 26080, 25947, 0, 27649, 27649, 29128, 27650, 24580, 28032, 0, 27651, 31680, 0, 24880, 27652, 27734, 0, 31200, 27654, 0, 0, 24643, 24577, 30720, 24578, 25376, 27656, 24690, 27819, 0, 0, 0, 0, 27328, 27659, 0, 24582, 24416, 0, 24584, 24662, 0, 0, 0, 0, 24342, 24747, 0, 24728, 31232, 27664, 23944, 24587, 32768, 27990, 23211, 0, 0, 0, 0, 0, 0, 31488, 24928, 0, 0, 27670, 0, 0, 24026, 24206, 26880, 0, 24675, 32768, 23725, 0, 27990, 24700, 24804, 28160, 25974, 24704, 41472, 0, 0, 0, 0, 0, 0, 24195, 0, 36864, 25930, 24678, 0, 0, 24197, 27680, 0, 0, 32256, 0, 25940, 0, 22742, 23147, 0, 0, 0, 0, 29128, 27650, 31296, 27652, 0, 27654, 22066, 27656, 0, 0, 23042, 27660, 27904, 25259, 24206, 27664, 32768, 0, 0, 27691, 0, 0, 0, 27672, 0, 28160, 0, 0, 24211, 24276, 0, 27680, 27776, 21922, 24218, 28672, 0, 0, 28416, 0, 23072, 0, 24274, 0, 0, 23112, 24050, 28672, 0, 26240, 26000, 28672, 26000]
def v60 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 31136, 31168, 31232, 0, 27706, 27762, 25376, 0, 24678, 24578, 32768, 24195, 0, 29128, 0, 24230, 25892, 24342, 0, 0, 0, 0, 25947, 25974, 26027, 23725, 24608, 23944, 0, 0, 22055, 0, 27307, 0, 24416, 24274, 27680, 0, 0, 24605, 23211, 24325, 24350, 24643, 23042, 24700, 0, 24928, 24584, 27649, 0, 27650, 0, 27654, 0, 27670, 0, 27734, 0, 27990, 0, 0, 24880, 22742, 24747, 0, 0, 27244, 27272, 27328, 24218, 27664, 0, 0, 25940, 0, 26000, 28672, 26240, 23112, 0, 0, 0, 24582, 23072, 0, 27650, 0, 0, 24578, 0, 0, 27776, 24026, 0, 24690, 0, 0, 24662, 0, 0, 21922, 25259, 0, 27649, 0, 27651, 0, 27659, 0, 27691, 0, 27819, 0, 23147, 24728, 0, 0, 22400, 0, 24197, 0, 24211, 27652, 0, 21522, 24580, 25930, 24577, 27904, 24704, 26080, 24804, 0, 0, 24592, 0, 22066, 24206, 26785, 0, 0, 27656, 0, 25088, 24584, 24050, 0, 28160, 0, 24587, 0, 0, 24650, 24675, 24726, 0]
def v61 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 31200, 31296, 31488, 0, 0, 27990, 25584, 0, 24880, 24852, 32768, 0, 0, 29128, 0, 27652, 0, 27664, 0, 0, 0, 0, 26000, 28672, 0, 24276, 27654, 0, 25080, 30720, 24206, 0, 28032, 0, 27656, 0, 27680, 0, 27776, 27660, 28160, 0, 26880, 0, 0, 28416, 27672, 0, 0]
def v62 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 31680, 32256, 0, 0, 28672, 0, 36864, 0, 0, 32768, 0, 0]
def v63 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0]
def v64 : PackedVec.Vec 40 := PackedVec.make 40 [0, 41472]
def v65 : PackedVec.Vec 40 := PackedVec.make 40 [27649, 27649, 27650, 27651, 27654, 31136, 31168, 31232, 27734, 27819, 27990, 25376, 24728, 24880, 24578, 32768, 24195, 24197, 29128, 27272, 27652, 25892, 27664, 24580, 25930, 25940, 27904, 26000, 28672, 26240, 23725, 24608, 24592, 0, 24582, 24206, 26785, 27650, 0, 27656, 24578, 27680, 24584, 27776, 24605, 28160, 24690, 24587, 24643, 24662, 24700, 24675, 24928, 25259]
def v66 : PackedVec.Vec 40 := PackedVec.make 40 [29128, 27650, 27652, 27656, 27664, 31136, 31168, 31232, 27904, 28160, 28672, 26240, 24728, 24880, 24700, 32768, 24928, 25259]
def v67 : PackedVec.Vec 40 := PackedVec.make 40 [31168, 31232, 27904, 32768, 28672, 31136]
def v68 : PackedVec.Vec 40 := PackedVec.make 40 [31168, 32768]
def v69 : PackedVec.Vec 40 := PackedVec.make 40 [29128, 28032, 27652, 27656, 27664, 31200, 31296, 31488, 27660, 28160, 28672, 26880, 24276, 27654, 28416, 32768, 30720, 24206]
def v70 : PackedVec.Vec 40 := PackedVec.make 40 [31296, 31488, 28416, 32768, 30720, 31200]
def v71 : PackedVec.Vec 40 := PackedVec.make 40 [31296, 32768]
def v72 : PackedVec.Vec 40 := PackedVec.make 40 [36864, 32256, 0, 32768, 28672, 0]
def v73 : PackedVec.Vec 40 := PackedVec.make 40 [36864, 32768]
def v74 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41558, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41643, 0, 0, 36865, 0, 38838, 0, 0, 33082, 36867, 0, 0, 36974, 41728, 38920, 0, 43691, 36870, 0, 0, 37320, 41600, 0, 0, 0, 0, 0, 37035, 0, 0, 0, 0, 0, 36875, 0, 32867, 36512, 0, 0, 0, 49152, 34816, 33116, 0, 34576, 0, 0, 35551, 36038, 0, 37012, 34596, 41984, 37206, 38960, 0, 39934, 0, 0, 0, 0, 0, 36295, 0, 0, 0, 34112, 0, 36894, 43691, 0, 0, 0, 42624, 0, 0, 36309, 0, 36942, 0, 0, 36922, 0, 36316, 35677, 41664, 36326, 0, 0, 0, 36410, 42240, 0, 35840, 39000, 0, 32900, 36896, 0, 33174, 43691, 33904, 41515, 0, 31720, 37547, 0, 36979, 34640, 55296, 40960, 36344, 37320, 0, 0, 41600, 0, 32282, 0, 36872, 0, 0, 36112, 33440, 37547, 0, 37088, 46080, 0, 36907, 0, 32858, 0, 37035, 39040, 0, 55296, 41473, 41474, 0, 41476, 34562, 41478, 0, 41480, 0, 36865, 36866, 41484, 41728, 0, 0, 41488, 36872, 0, 0, 34688, 37888, 37120, 37092, 41496, 36880, 41984, 0, 0, 0, 0, 36400, 41504, 36888, 0, 37376, 49152, 32366, 0, 42240, 0, 36896, 0, 36438, 32904, 0, 37016, 36879, 41520, 0, 32288, 37392, 34720, 32067, 0, 0, 0, 0, 0, 0, 0, 37888, 0, 0, 41536, 34987, 0, 0, 0, 0, 0, 32883, 43008, 38230, 33451, 39360, 0, 34667, 43008, 0, 0]
def v75 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 41515, 41558, 41643, 0, 36942, 37016, 36866, 0, 32904, 0, 43691, 0, 36344, 38838, 36512, 0, 0, 0, 0, 38920, 38960, 39040, 34596, 0, 0, 31720, 0, 33082, 33116, 40960, 36865, 0, 36410, 0, 0, 32366, 36907, 34816, 34640, 0, 0, 0, 0, 32858, 0, 0, 0, 39934, 41474, 0, 41480, 0, 41504, 36872, 41600, 36894, 41984, 36979, 0, 37320, 34112, 37120, 33174, 0, 0, 0, 0, 36326, 0, 36438, 34562, 0, 34688, 0, 0, 0, 34667, 38230, 34987, 0, 36872, 0, 0, 0, 0, 0, 36867, 34576, 0, 0, 36038, 36112, 37035, 0, 32288, 0, 35840, 0, 32883, 37888, 36896, 41473, 0, 41476, 0, 41488, 0, 41536, 36879, 41728, 36922, 34720, 37092, 33904, 0, 0, 0, 36295, 0, 36316, 0, 36400, 32282, 36870, 0, 36865, 0, 0, 0, 37206, 0, 35551, 0, 0, 0, 0, 33440, 0, 35677, 0, 37376, 0, 36875, 0, 33451, 0, 32067, 36880, 37547, 0, 36974, 37012, 37088, 32867, 32900]
def v76 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 41600, 41728, 41984, 0, 0, 37320, 0, 49152, 0, 0, 43691, 0, 41478, 0, 41496, 0, 0, 0, 0, 39000, 43008, 39360, 0, 0, 36888, 0, 0, 36309, 0, 0, 0, 41484, 0, 41520, 0, 41664, 0, 42240, 37035, 0, 37547, 0, 0, 0, 37392, 37888, 36896]
def v77 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 42240, 43008, 0, 0, 0, 42624, 49152, 46080, 0, 43691]
def v78 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 55296]
def v79 : PackedVec.Vec 40 := PackedVec.make 40 [0, 55296]
def v80 : PackedVec.Vec 40 := PackedVec.make 40 [41473, 41474, 41476, 41480, 41488, 41504, 41536, 41600, 41728, 41984, 36979, 37092, 37320, 36866, 37120, 33174, 36295, 43691, 36316, 36344, 38838, 36512, 36870, 34562, 36865, 34688, 38920, 38960, 39040, 34667, 38230, 34987, 31720, 36872, 33082, 33440, 40960, 36865, 0, 37376, 34576, 36875, 32366, 36907, 36112, 37035, 36880, 37547, 0, 36974, 37012, 37088, 37888, 36896]
def v81 : PackedVec.Vec 40 := PackedVec.make 40 [41473, 41474, 41476, 41480, 41488, 41504, 41536, 41600, 41728, 41984, 39040, 37547, 38230, 36974, 37120, 37088, 37888, 43691]
def v82 : PackedVec.Vec 40 := PackedVec.make 40 [41536, 41600, 41728, 41984, 41488, 43691]
def v83 : PackedVec.Vec 40 := PackedVec.make 40 [41728, 43691]
def v84 : PackedVec.Vec 40 := PackedVec.make 40 [0, 41478, 41484, 41496, 41520, 0, 41664, 41600, 42240, 43008, 39360, 37547, 37320, 36888, 49152, 37392, 37888, 43691]
def v85 : PackedVec.Vec 40 := PackedVec.make 40 [41664, 41600, 49152, 43008, 41520, 43691]
def v86 : PackedVec.Vec 40 := PackedVec.make 40 [49152, 43691]
def v87 : PackedVec.Vec 40 := PackedVec.make 40 [0, 42624, 49152, 46080, 0, 43691]
def v88 : PackedVec.Vec 40 := PackedVec.make 40 [49152, 46080]
def v89 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49456, 0, 62464, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 55980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62976, 0, 49856, 0, 0, 0, 0, 0, 55340, 0, 47677, 48650, 0, 55412, 48052, 0, 53515, 54488, 0, 54614, 0, 0, 49350, 48460, 65536, 62272, 0, 49760, 0, 0, 55980, 0, 49400, 0, 0, 0, 56320, 0, 51948, 0, 49408, 0, 82944, 0, 0, 0, 0, 51845, 0, 48387, 0, 0, 0, 0, 0, 0, 48390, 0, 0, 49184, 73728, 48700, 51860, 50160, 49356, 55524, 0, 0, 0, 0, 53083, 53570, 55360, 54544, 0, 0, 0, 0, 64512, 50176, 0, 0, 51880, 49452, 0, 51784, 45484, 0, 46294, 62336, 0, 49216, 0, 49704, 0, 49210, 0, 55297, 58256, 55299, 55300, 49156, 62592, 0, 55304, 0, 0, 0, 55308, 55552, 44132, 0, 55312, 49300, 0, 52054, 0, 0, 46084, 52160, 55320, 51894, 55808, 0, 55297, 55298, 55297, 55298, 55328, 58256, 65536, 55300, 0, 49160, 0, 56064, 55382, 0, 0, 55302, 0, 63360, 0, 0, 55344, 49760, 0, 55304, 56320, 55468, 0, 0, 0, 62400, 48422, 55308, 48552, 0, 0, 0, 55360, 49286, 55552, 49154, 43844, 61440, 48436, 49156, 57344, 0, 0, 55312, 0, 49380, 56832, 55638, 0, 0, 0, 0, 0, 0, 48548, 0, 0, 54656, 0, 55318, 46224, 0, 48100, 49164, 57344, 48832, 0, 0, 52480, 49168, 52000, 49324, 57344, 0, 52000, 0]
def v90 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 62272, 62336, 62464, 0, 55412, 55524, 0, 0, 49356, 49156, 65536, 48390, 0, 58256, 0, 48460, 51784, 0, 0, 0, 0, 0, 51894, 51948, 52054, 0, 49216, 0, 0, 0, 55297, 0, 54614, 0, 48832, 48548, 55360, 0, 0, 49210, 0, 48650, 48700, 49286, 46084, 49400, 0, 49856, 0, 55298, 0, 55300, 0, 55308, 0, 55340, 0, 55468, 0, 55980, 0, 0, 49760, 45484, 0, 0, 0, 54488, 54544, 54656, 48436, 55328, 0, 0, 51880, 0, 52000, 57344, 52480, 46224, 0, 0, 0, 49164, 0, 0, 55300, 0, 0, 49156, 0, 0, 55552, 48052, 0, 49380, 0, 0, 49324, 0, 0, 43844, 55297, 0, 55298, 0, 55302, 0, 55318, 0, 55382, 0, 55638, 0, 46294, 49456, 0, 0, 48387, 0, 53083, 0, 48422, 55304, 0, 51845, 49160, 51860, 49154, 55808, 49408, 52160, 0, 0, 47677, 49184, 0, 44132, 53515, 53570, 0, 0, 55312, 0, 50176, 49168, 48100, 0, 56320, 0, 0, 0, 0, 49300, 49350, 49452]
def v91 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 62400, 62592, 62976, 0, 0, 55980, 55299, 0, 49760, 49704, 65536, 0, 0, 58256, 0, 55304, 0, 0, 0, 0, 0, 0, 52000, 57344, 0, 48552, 55308, 0, 50160, 61440, 55297, 0, 56064, 0, 55312, 0, 55360, 0, 55552, 55320, 56320, 0, 0, 0, 0, 56832, 55344, 0]
def v92 : PackedVec.Vec 40 := PackedVec.make 40 [0, 0, 0, 0, 0, 0, 0, 63360, 64512, 0, 0, 57344, 0, 73728, 0, 0, 65536, 0]
def v93 : PackedVec.Vec 40 := PackedVec.make 40 (v58.vals.map fun x => 3*x)
def v94 : PackedVec.Vec 40 := PackedVec.make 40 [55297, 55298, 55298, 55300, 55302, 55308, 62272, 62336, 62464, 55468, 55638, 55980, 46294, 49456, 49760, 49156, 65536, 48390, 53083, 58256, 54544, 55304, 51784, 55328, 49160, 51860, 51880, 55808, 52000, 57344, 52480, 46224, 49216, 49184, 0, 49164, 55297, 53570, 55300, 0, 55312, 49156, 55360, 49168, 55552, 49210, 56320, 49380, 48700, 49286, 49324, 49400, 49350, 49856]
def v95 : PackedVec.Vec 40 := PackedVec.make 40 [55297, 58256, 55300, 55304, 55312, 55328, 62272, 62336, 62464, 55808, 56320, 57344, 52480, 49456, 49760, 49400, 65536, 49856]
def v96 : PackedVec.Vec 40 := PackedVec.make 40 [62272, 62336, 62464, 55808, 65536, 57344]
def v97 : PackedVec.Vec 40 := PackedVec.make 40 [65536, 62336]
def v98 : PackedVec.Vec 40 := PackedVec.make 40 [55297, 58256, 56064, 55304, 55312, 0, 62400, 62592, 62976, 55320, 56320, 57344, 55299, 48552, 55308, 56832, 65536, 61440]
def v99 : PackedVec.Vec 40 := PackedVec.make 40 [62400, 62592, 62976, 56832, 65536, 61440]
def v100 : PackedVec.Vec 40 := PackedVec.make 40 [65536, 62592]
def v101 : PackedVec.Vec 40 := PackedVec.make 40 [0, 73728, 64512, 0, 65536, 57344]
def v102 : PackedVec.Vec 40 := PackedVec.make 40 [65536, 73728]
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
def gd8 : PreparedGroups.GData 40 5 := ⟨v59,#[v60, v61, v62, v63, v64],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd9 : PreparedGroups.GData 40 5 := ⟨v74,#[v75, v76, v77, v78, v79],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def gd10 : PreparedGroups.GData 40 5 := ⟨v89,#[v90, v91, v92, v63, v93],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd0 : PreparedGroups.PData 40 5 := ⟨gd7,#[#[v43, v49, v50, v51, v52], #[v48, v44, v53, v54, v55], #[v48, v48, v45, v56, v57], #[v48, v48, v48, v46, v58], #[v48, v48, v48, v48, v47]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd1 : PreparedGroups.PData 40 5 := ⟨gd8,#[#[v60, v65, v66, v67, v68], #[v48, v61, v69, v70, v71], #[v48, v48, v62, v72, v73], #[v48, v48, v48, v63, v47], #[v48, v48, v48, v48, v64]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd2 : PreparedGroups.PData 40 5 := ⟨gd9,#[#[v75, v80, v81, v82, v83], #[v48, v76, v84, v85, v86], #[v48, v48, v77, v87, v88], #[v48, v48, v48, v78, v79], #[v48, v48, v48, v48, v79]],by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
def pd3 : PreparedGroups.PData 40 5 := ⟨gd10,#[#[v90, v94, v95, v96, v97], #[v48, v91, v98, v99, v100], #[v48, v48, v92, v101, v102], #[v48, v48, v48, v63, v47], #[v48, v48, v48, v48, v93]],by decide +kernel⟩

lemma checked_raw_zero : ∀ r : Fin 243, U 30 table 0 r.val=0 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req58 : gd0.raw.vals = row 58 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req59 : gd1.raw.vals = row 59 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req60 : gd2.raw.vals = row 60 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req61 : gd3.raw.vals = row 61 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req62 : gd4.raw.vals = row 62 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req63 : gd5.raw.vals = row 63 := by decide +kernel
set_option maxRecDepth 24000 in
lemma req64 : gd6.raw.vals = row 64 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq29 : pd0.group.raw.vals = maskedRow 29 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq30 : pd1.group.raw.vals = maskedRow 30 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq31 : pd2.group.raw.vals = maskedRow 31 33 := by decide +kernel
set_option maxRecDepth 24000 in
lemma meq32 : pd3.group.raw.vals = maskedRow 32 33 := by decide +kernel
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
lemma cb29_29 : checkCosts 29 29=true := prepared_cost pd0 pd0 gd0 (meq29.trans (masked_high (a:=29) (b:=29) (by decide)).symm) (meq29.trans (masked_high (a:=29) (b:=29) (by decide)).symm) req58 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_30 : checkCosts 29 30=true := prepared_cost pd0 pd1 gd1 (meq29.trans (masked_high (a:=29) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=29) (by decide)).symm) req59 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_31 : checkCosts 29 31=true := prepared_cost pd0 pd2 gd2 (meq29.trans (masked_high (a:=29) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=29) (by decide)).symm) req60 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb29_32 : checkCosts 29 32=true := prepared_cost pd0 pd3 gd3 (meq29.trans (masked_high (a:=29) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=29) (by decide)).symm) req61 (by decide +kernel)
#check cb29_32
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb30_30 : checkCosts 30 30=true := prepared_cost pd1 pd1 gd2 (meq30.trans (masked_high (a:=30) (b:=30) (by decide)).symm) (meq30.trans (masked_high (a:=30) (b:=30) (by decide)).symm) req60 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb30_31 : checkCosts 30 31=true := prepared_cost pd1 pd2 gd3 (meq30.trans (masked_high (a:=30) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=30) (by decide)).symm) req61 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb30_32 : checkCosts 30 32=true := prepared_cost pd1 pd3 gd4 (meq30.trans (masked_high (a:=30) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=30) (by decide)).symm) req62 (by decide +kernel)
#check cb30_32
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb31_31 : checkCosts 31 31=true := prepared_cost pd2 pd2 gd4 (meq31.trans (masked_high (a:=31) (b:=31) (by decide)).symm) (meq31.trans (masked_high (a:=31) (b:=31) (by decide)).symm) req62 (by decide +kernel)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb31_32 : checkCosts 31 32=true := prepared_cost pd2 pd3 gd5 (meq31.trans (masked_high (a:=31) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=31) (by decide)).symm) req63 (by decide +kernel)
#check cb31_32
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma cb32_32 : checkCosts 32 32=true := prepared_cost pd3 pd3 gd6 (meq32.trans (masked_high (a:=32) (b:=32) (by decide)).symm) (meq32.trans (masked_high (a:=32) (b:=32) (by decide)).symm) req64 (by decide +kernel)
#check cb32_32

lemma chunkCosts : ∀ a b, 29≤a → a≤32 → a≤b → b≤32 → checkCosts a b=true := by
  intro a b h1 h2 ha hb
  interval_cases a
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
#print axioms chunkCosts
end PackedPeriodic
