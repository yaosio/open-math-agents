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
def table : PeriodicMasked.T := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0],
  #[27, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 0, 24, 0, 0],
  #[27, 28, 2, 30, 4, 32, 6, 7, 8, 36, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 24, 25, 26],
  #[54, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 14, 42, 16, 17, 45, 19, 20, 48, 22, 23, 24, 25, 26],
  #[81, 55, 56, 57, 31, 32, 60, 34, 35, 63, 64, 38, 39, 40, 41, 42, 43, 44, 72, 46, 20, 48, 49, 50, 51, 52, 26],
  #[108, 82, 56, 84, 58, 32, 60, 61, 62, 90, 64, 65, 66, 40, 68, 96, 70, 44, 72, 73, 74, 75, 76, 50, 78, 52, 80],
  #[162, 109, 110, 111, 112, 86, 114, 88, 62, 144, 91, 92, 120, 67, 95, 96, 97, 98, 126, 100, 128, 102, 76, 104, 105, 79, 80],
  #[243, 163, 164, 192, 112, 140, 168, 115, 116, 171, 145, 146, 147, 148, 122, 150, 124, 152, 180, 127, 128, 156, 130, 104, 132, 160, 80],
  #[324, 244, 218, 246, 220, 194, 222, 196, 224, 252, 172, 200, 228, 256, 176, 204, 151, 152, 288, 208, 182, 210, 184, 185, 240, 160, 161],
  #[486, 325, 326, 327, 328, 275, 384, 304, 224, 360, 280, 254, 336, 256, 257, 312, 259, 260, 342, 289, 290, 291, 292, 320, 294, 241, 296],
  #[729, 487, 488, 489, 436, 410, 492, 385, 440, 576, 388, 416, 444, 364, 392, 420, 448, 368, 504, 370, 344, 480, 400, 320, 456, 322, 512],
  #[972, 730, 650, 732, 652, 545, 654, 574, 656, 738, 577, 578, 768, 580, 608, 582, 475, 584, 720, 640, 560, 588, 508, 482, 672, 592, 512],
  #[1458, 973, 974, 975, 976, 896, 978, 763, 872, 1008, 820, 740, 984, 769, 770, 960, 880, 800, 1152, 721, 776, 912, 832, 725, 888, 1024, 728],
  #[2187, 1459, 1460, 1461, 1300, 1220, 1464, 1168, 1304, 1467, 1090, 1280, 1308, 1120, 1148, 1230, 1312, 1016, 1476, 1153, 1154, 1344, 1156, 1184, 1536, 1024, 1160],
  #[2916, 2188, 1946, 2190, 1948, 1760, 1950, 1708, 1952, 2304, 1792, 1442, 1956, 1552, 1526, 1824, 1744, 1664, 2016, 1558, 1640, 1776, 1480, 2048, 1968, 1537, 1538],
  #[4374, 2917, 2918, 2919, 2920, 2624, 2922, 2275, 2600, 2952, 2440, 2306, 2928, 2308, 2336, 2688, 2608, 2312, 2934, 2368, 2180, 3072, 2560, 2048, 2616, 2320, 2240],
  #[6561, 4375, 4376, 4377, 3892, 3650, 4380, 3409, 3896, 4383, 3520, 3116, 3900, 3280, 3416, 3660, 3904, 2960, 4608, 4096, 3584, 3936, 3073, 3074, 3912, 3076, 3104],
  #[8748, 6562, 5834, 6564, 5836, 5216, 5838, 5110, 5840, 6570, 5248, 4736, 5844, 4360, 4550, 6144, 5200, 5120, 5904, 4636, 4880, 5232, 4612, 4640, 5856, 4480, 4616],
  #[13122, 8749, 8750, 8751, 8752, 7808, 8754, 6811, 7784, 9216, 7300, 8192, 8760, 7168, 6818, 7872, 7792, 6146, 8766, 6175, 7040, 7824, 6232, 6152, 7800, 6208, 6560],
  #[19683, 13123, 13124, 13125, 11668, 10940, 13128, 10240, 11672, 13131, 10432, 9272, 11676, 9760, 10220, 10950, 11680, 9224, 13140, 9280, 10496, 11712, 9472, 8960, 11688, 9232, 8720],
  #[26244, 19684, 17498, 19686, 17500, 15584, 17502, 15316, 17504, 19692, 15616, 12350, 17508, 14080, 13622, 15648, 15568, 12464, 18432, 13870, 14600, 15600, 16384, 12416, 17520, 13120, 14336],
  #[39366, 26245, 26246, 26247, 26248, 23360, 26250, 20419, 23336, 26280, 21880, 18560, 26256, 20992, 20480, 23424, 23344, 18944, 26262, 18487, 20864, 23376, 18544, 18464, 23352, 18250, 19520],
  #[59049, 39367, 39368, 39369, 34996, 32810, 39372, 30625, 35000, 39375, 31168, 27740, 35004, 29200, 30632, 32820, 35008, 32768, 39384, 27721, 31232, 35040, 24700, 26240, 35016, 28672, 28160],
  #[78732, 59050, 52490, 59052, 52492, 46688, 52494, 45934, 52496, 59058, 46720, 36974, 52500, 41728, 43691, 46752, 46672, 37196, 52560, 41572, 43760, 46704, 37120, 37547, 52512, 39040, 41984],
  #[118098, 78733, 78734, 78735, 78736, 70016, 78738, 65536, 69992, 78768, 65620, 55442, 78744, 62464, 61250, 70080, 70000, 49589, 78750, 55423, 62336, 70032, 55480, 57344, 70008, 56320, 58400]
]
def reps : Array (Nat×Nat) := #[(0,0), (0,0), (0,1), (1,0), (0,2), (0,5), (1,1), (0,16), (0,3), (2,0), (0,6), (0,13), (1,2), (0,8), (0,17), (1,5), (0,4), (0,15), (2,1), (0,12), (0,7), (1,4), (0,14), (0,11), (1,3), (0,10), (0,9)]
lemma rep_checked : ∀ r : Fin 27, r.val≠0 →
    let z := reps[r.val]?.getD (0,0)
    z.1<3 ∧ z.2<groupLen 3 z.1 ∧ residue 3 z.1 z.2=r.val := by decide +kernel
lemma covers : Covers 3 := by
  intro r hr hn
  have hh := rep_checked ⟨r,hr⟩ hn
  exact ⟨_,hh.1,_,hh.2.1,hh.2.2⟩
lemma periods : Periods 3 := by
  intro v hv
  have h : ∀ i : Fin 3, 2^(groupLen 3 i.val)%3^(3-i.val)=1 := by decide +kernel
  exact h ⟨v,hv⟩
lemma table_size : ∀ i : Fin 33, (table[i.val]?.getD #[]).size=27 := by decide +kernel
lemma idx_lt (k : ℕ) : idx 30 k < 33 := by unfold idx; split <;> omega

def row (k : ℕ) : List ℕ :=
  (table[idx 30 k]?.getD #[]).toList.map (fun x => 3^((k-30)/3)*x)
lemma row_len (k : ℕ) : (row k).length=27 := by
  simp only [row,List.length_map,Array.length_toList]
  exact table_size ⟨idx 30 k,idx_lt k⟩
lemma row_get (k r : ℕ) (hr : r<27) : (row k)[r]'(by rwa [row_len]) = U 30 table k r := by
  simp only [row,List.getElem_map,Array.getElem_toList,U]
  have hidx : r < (table[idx 30 k]?.getD #[]).size := by rw [table_size ⟨idx 30 k,idx_lt k⟩]; exact hr
  have hh := Array.getElem?_eq_getElem hidx
  rw [hh,Option.getD_some]

def maskedRow (a b : ℕ) : List ℕ :=
  if 33≤a+b ∧ 3≤a then
    (row a).zipWith (fun x y => if x≤3*y then 0 else x) (row (a-3))
  else row a
lemma masked_len (a b : ℕ) : (maskedRow a b).length=27 := by
  unfold maskedRow
  split <;> simp [row_len]
lemma masked_get (a b r : ℕ) (hr : r<27) (hd : ¬dominated 30 table a b r) :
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
  addCheck 64 A B C && groupCheck 64 3 A B C

def checkA (a : ℕ) : Bool := (List.range 33).all fun b => if a≤b then checkCosts a b else true

lemma checkCosts_sound {a b r s : ℕ} (hc : checkCosts a b = true)
  (hr : r<27) (hs : s<27) (h₁ : 0<U 30 table a r) (h₂ : 0<U 30 table b s)
  (hd₁ : ¬dominated 30 table a b r) (hd₂ : ¬dominated 30 table b a s) :
  U 30 table a r+U 30 table b s≤U 30 table (a+b) ((r+s)%27) ∧
  U 30 table a r*U 30 table b s≤U 30 table (a+b) ((r*s)%27) := by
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
  have hLen : C.length=27 := row_len (a+b)
  have hCa : C[(r+s)%C.length]'(Nat.mod_lt _ hC)=U 30 table (a+b) ((r+s)%27) := by
    have hh := row_get (a+b) ((r+s)%27) (by omega)
    refine Eq.trans ?_ hh
    congr 1
    rw [hLen]
  have hCm : C[(r*s)%C.length]'(Nat.mod_lt _ hC)=U 30 table (a+b) ((r*s)%27) := by
    have hh := row_get (a+b) ((r*s)%27) (by omega)
    refine Eq.trans ?_ hh
    congr 1
    rw [hLen]
  change A[r]+B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) at ha
  change A[r]*B[s]≤C[(r*s)%C.length]'(Nat.mod_lt _ hC) at hm
  rw [hAr,hBs,hCa] at ha
  rw [hAr,hBs,hCm] at hm
  exact ⟨ha,hm⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca0 : checkA 0=true := by decide +kernel
#check ca0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca1 : checkA 1=true := by decide +kernel
#check ca1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca2 : checkA 2=true := by decide +kernel
#check ca2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca3 : checkA 3=true := by decide +kernel
#check ca3

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca4 : checkA 4=true := by decide +kernel
#check ca4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca5 : checkA 5=true := by decide +kernel
#check ca5

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca6 : checkA 6=true := by decide +kernel
#check ca6

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca7 : checkA 7=true := by decide +kernel
#check ca7

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca8 : checkA 8=true := by decide +kernel
#check ca8

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca9 : checkA 9=true := by decide +kernel
#check ca9

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca10 : checkA 10=true := by decide +kernel
#check ca10

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca11 : checkA 11=true := by decide +kernel
#check ca11

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca12 : checkA 12=true := by decide +kernel
#check ca12

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca13 : checkA 13=true := by decide +kernel
#check ca13

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca14 : checkA 14=true := by decide +kernel
#check ca14

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca15 : checkA 15=true := by decide +kernel
#check ca15

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca16 : checkA 16=true := by decide +kernel
#check ca16

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca17 : checkA 17=true := by decide +kernel
#check ca17

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca18 : checkA 18=true := by decide +kernel
#check ca18

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca19 : checkA 19=true := by decide +kernel
#check ca19

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca20 : checkA 20=true := by decide +kernel
#check ca20

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca21 : checkA 21=true := by decide +kernel
#check ca21

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca22 : checkA 22=true := by decide +kernel
#check ca22

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca23 : checkA 23=true := by decide +kernel
#check ca23

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca24 : checkA 24=true := by decide +kernel
#check ca24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca25 : checkA 25=true := by decide +kernel
#check ca25

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca26 : checkA 26=true := by decide +kernel
#check ca26

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca27 : checkA 27=true := by decide +kernel
#check ca27

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca28 : checkA 28=true := by decide +kernel
#check ca28

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca29 : checkA 29=true := by decide +kernel
#check ca29

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca30 : checkA 30=true := by decide +kernel
#check ca30

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca31 : checkA 31=true := by decide +kernel
#check ca31

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma ca32 : checkA 32=true := by decide +kernel
#check ca32

lemma allA : ∀ a≤32, checkA a=true := by
  intro a ha
  interval_cases a
  · exact ca0
  · exact ca1
  · exact ca2
  · exact ca3
  · exact ca4
  · exact ca5
  · exact ca6
  · exact ca7
  · exact ca8
  · exact ca9
  · exact ca10
  · exact ca11
  · exact ca12
  · exact ca13
  · exact ca14
  · exact ca15
  · exact ca16
  · exact ca17
  · exact ca18
  · exact ca19
  · exact ca20
  · exact ca21
  · exact ca22
  · exact ca23
  · exact ca24
  · exact ca25
  · exact ca26
  · exact ca27
  · exact ca28
  · exact ca29
  · exact ca30
  · exact ca31
  · exact ca32

lemma small : PeriodicMasked.Small 27 30 table := by
  intro a b r s hab hb hr hs h₁ h₂ hd₁ hd₂
  have h := List.all_eq_true.mp (allA a (by omega)) b (List.mem_range.mpr (by omega))
  rw [if_pos hab] at h
  exact checkCosts_sound h hr hs h₁ h₂ hd₁ hd₂

theorem bound {n k : ℕ} (h : PeriodicMasked.Reachable n k) : n≤U 30 table k (n%27) :=
  PeriodicMasked.bound small (by decide) (by decide) h
#print axioms bound
end PackedPeriodic
