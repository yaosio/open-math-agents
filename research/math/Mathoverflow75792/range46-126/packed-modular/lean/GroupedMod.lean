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

def groupCheck (w e : ℕ) (A B C : List ℕ) : Bool :=
  decide (A.length=3^e) && decide (B.length=3^e) && decide (C.length=3^e) &&
  decide ((A[0]?.getD 0)*rowMax B ≤ C[0]?.getD 0) &&
  decide (rowMax A*(B[0]?.getD 0) ≤ C[0]?.getD 0) &&
  (List.range e).all fun v => (List.range e).all fun u =>
    let a := groupValues e v A
    let b := groupValues e u B
    let t := v+u
    if e≤t then decide (rowMax a*rowMax b≤C[0]?.getD 0) else
      mulCheck w (project (groupLen e t) a) (project (groupLen e t) b) (groupValues e t C)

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
    let pa := project L a
    let pb := project L b
    let c := groupValues e t C
    have hpi : i%L<pa.length := by dsimp [pa]; rw [project_length]; exact Nat.mod_lt _ hL
    have hpj : j%L<pb.length := by dsimp [pb]; rw [project_length]; exact Nat.mod_lt _ hL
    have hcl : c.length=L := groupValues_length _ _ _
    have hcp : 0<c.length := by omega
    have hmul := mulCheck_sound hblock hpi hpj hcp
    have hpa : a[i] ≤ pa[i%L] := project_bound hL hia
    have hpb : b[j] ≤ pb[j%L] := project_bound hL hjb
    have hprod := (Nat.mul_le_mul hpa hpb).trans hmul
    rw [hg₁,hg₂] at hprod
    have he : ((i%L+j%L)%c.length)=(i+j)%L := by rw [hcl,←Nat.add_mod]
    have hg : c[(i%L+j%L)%c.length]'(Nat.mod_lt _ hcp) =
        C[residue e t ((i+j)%L)]'(by rw [hcLen]; exact residue_lt (Nat.le_of_lt ht)) := by
      have hh := groupValues_get (j:=(i+j)%L) hcLen ht (Nat.mod_lt _ hL)
      calc
        c[(i%L+j%L)%c.length]'(Nat.mod_lt _ hcp) = c[(i+j)%L]'(by rw [hcl]; exact Nat.mod_lt _ hL) := by congr 1
        _ = _ := hh
    change A[r]*B[s] ≤ c[(i%L+j%L)%c.length]'(Nat.mod_lt _ hcp) at hprod
    rw [hg] at hprod
    have hz := residue_mul (i:=i) (j:=j) ht (hper t ht)
    rw [he₁,he₂,←hcLen] at hz
    calc
      A[r]*B[s] ≤ C[residue e t ((i+j)%L)]'(by rw [hcLen]; exact residue_lt (Nat.le_of_lt ht)) := hprod
      _ = C[(r*s)%C.length]'(Nat.mod_lt _ hC) := by congr 1; exact hz.symm

end GroupedMod

#print axioms GroupedMod.groupCheck_sound
