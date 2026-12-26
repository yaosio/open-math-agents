import Mathlib.GroupTheory.Perm.Fin

/-! Every even permutation admits a full-cycle partner.
We absorb two transpositions at once. Each of two cycles is cut in two,
then the same transposition rejoins both. See absorb and common_join.
Checked with Lean and Mathlib v4.37.1. -/
namespace CyclePartner
variable {A : Type}

abbrev Bij (f : A → A) := Function.Bijective f

private theorem comp_bij (f g : A → A) (hf : Bij f) (hg : Bij g) :
    Bij (g ∘ f) := hg.comp hf

def Full (f : A → A) : Prop :=
  Bij f ∧ ∀ P : A → Prop, (∀ x, P x → P (f x)) → ∀ x y, P x → P y

variable [DecidableEq A]

def sw (a b x : A) := if x = a then b else if x = b then a else x
@[simp] theorem left (a b : A) : sw a b a = b := by simp [sw]
@[simp] theorem right (a b : A) : sw a b b = a := by simp [sw]
@[simp] theorem twice (a b x : A) : sw a b (sw a b x) = x := by
  by_cases h : x = a
  · simp [h]
  by_cases k : x = b
  · simp [k]
  simp [sw,h,k]

theorem bij_sw (a b : A) : Bij (sw a b) :=
  ⟨fun x y h => by simpa using congrArg (sw a b) h, fun x => ⟨_,twice a b x⟩⟩

theorem commute {B : Type} [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (a b x : A) : f (sw a b x) = sw (f a) (f b) (f x) := by
  simp [sw,hf.eq_iff,apply_ite f]

private inductive Before (f : A → A) (a b : A) : A → Prop
  | here : Before f a b a
  | prev (x) : x ≠ b → Before f a b (f x) → Before f a b x

/-- The two parts are the segments ending at a and b. -/
def Two (g : A → A) : Prop :=
  Bij g ∧ ∃ S : A → Prop, (∃ x y, S x ∧ ¬ S y) ∧ (∀ x, S (g x) ↔ S x) ∧
    ∀ P : A → Prop, (∀ x, P x → P (g x)) → ∀ x y, (S x ↔ S y) → P x → P y

theorem split_cycle {f : A → A} (hf : Full f) {a b : A} (ne : a ≠ b) :
    Two (f ∘ sw a b) := by
  let S := Before f a b
  have sa : S a := .here
  have sb : ¬ S b := by intro h; cases h <;> contradiction
  have back : ∀ x, x ≠ b → S (f x) → S x := Before.prev
  have front : ∀ x, x ≠ a → S x → S (f x) := by
    intro x nx hx
    cases hx with
    | here => contradiction
    | prev _ _ h => exact h
  have fb : S (f b) := by
    apply Classical.byContradiction
    intro h
    apply hf.2 (fun x => ¬ S x) _ b a sb sa
    intro x nx hx
    by_cases e : x = b
    · exact h (e ▸ hx)
    exact nx (back x e hx)
  have fa : ¬ S (f a) := by
    intro h
    apply sb
    apply hf.2 S _ a b sa
    intro x hx
    by_cases e : x = a
    · subst x; exact h
    exact front x e hx
  have inv : ∀ x, S (f (sw a b x)) ↔ S x := by
    intro x
    by_cases h : x = a
    · simp [h,sa,fb]
    by_cases k : x = b
    · simp [k,sb,fa]
    simp only [sw,ite_eq_right h,ite_eq_right k]
    exact ⟨back _ k,front _ h⟩
  refine ⟨comp_bij (sw a b) f (bij_sw a b) hf.1,S,⟨a,b,sa,sb⟩,inv,?_⟩
  intro P step x y same hx
  simp only [Function.comp_apply] at step
  -- Restrict P to x's side. If it includes the endpoint on that
  -- side, add the whole other side, so the two cut ends agree.
  classical
  let Q := fun z => if (S z ↔ S x) then P z else if S x then P a else P b
  have ends : Q a ↔ Q b := by unfold Q; grind
  have closed : ∀ z, Q z → Q (f (sw a b z)) := by
    intro z
    have := inv z
    unfold Q
    have := step z
    grind
  have all := hf.2 Q (by
    intro z hz
    have hs : Q (sw a b z) := by unfold sw; grind
    simpa using closed _ hs) x y
  unfold Q at all
  grind

private theorem join {g : A → A} {S : A → Prop} (hg : Bij g)
    (inv : ∀ x, S (g x) ↔ S x)
    (part : ∀ P : A → Prop, (∀ x, P x → P (g x)) → ∀ x y, (S x ↔ S y) → P x → P y)
    {a b : A} (cross : ¬ (S a ↔ S b)) : Full (g ∘ sw a b) := by
  refine ⟨comp_bij (sw a b) g (bij_sw a b) hg,?_⟩
  intro P step x y hx
  simp only [Function.comp_apply] at step
  have equal : P a ↔ P b := by
    have run (c d : A) (hcd : ¬ (S c ↔ S d)) (pair : c = a ∧ d = b ∨ c = b ∧ d = a) (hc : P (g d)) : P d := by
      have cl : ∀ z, (P z ∧ (S z ↔ S d)) → P (g z) ∧ (S (g z) ↔ S d) := by
        intro z
        have hz := step z
        unfold sw at hz
        grind
      exact (part _ cl (g d) d (inv d) ⟨hc,inv d⟩).1
    constructor
    · intro h
      exact run a b cross (by simp) (by simpa using step a h)
    · intro h
      exact run b a (by grind) (by simp) (by simpa using step b h)
  have cl : ∀ z, P z → P (g z) := by
    intro z hz
    have hs : P (sw a b z) := by unfold sw; grind
    simpa using step _ hs
  have hp := part P cl
  grind

theorem common_join {f g : A → A} (hf : Two f) (hg : Two g) :
    ∃ a b, Full (f ∘ sw a b) ∧ Full (g ∘ sw a b) := by
  obtain ⟨bf,S,⟨a,b,sa,sb⟩,sf,pf⟩ := hf
  obtain ⟨bg,T,⟨c,d,tc,td⟩,sg,pg⟩ := hg
  have ex : ∃ x y, ¬ (S x ↔ S y) ∧ ¬ (T x ↔ T y) := by
    by_cases h : T a ↔ T b
    · by_cases k : T a
      · by_cases l : S d
        · exact ⟨b,d,by grind⟩
        · exact ⟨a,d,by grind⟩
      · by_cases l : S c
        · exact ⟨b,c,by grind⟩
        · exact ⟨a,c,by grind⟩
    exact ⟨a,b,by grind⟩
  obtain ⟨x,y,h,k⟩ := ex
  exact ⟨x,y,join bf sf pf h,join bg sg pg k⟩

/-- A swap on the left of a bijection is a swap on the right. -/
theorem pull {f : A → A} (hf : Bij f) {a b : A} (ne : a ≠ b) :
    ∃ x y, x ≠ y ∧ sw a b ∘ f = f ∘ sw x y := by
  obtain ⟨x,rfl⟩ := hf.2 a
  obtain ⟨y,rfl⟩ := hf.2 b
  exact ⟨x,y,fun h => ne (congrArg f h),funext fun z => (commute hf.1 x y z).symm⟩

/-- Absorb two left swaps. Undo the second swap on the right of both
permutations, then join the two resulting cuts simultaneously. -/
theorem absorb {g f : A → A} (hf : Full f) (h : Full (g ∘ f))
    {a b c d : A} (ab : a ≠ b) (cd : c ≠ d) :
    ∃ p, Full p ∧ Full ((sw c d ∘ sw a b ∘ g) ∘ p) := by
  obtain ⟨x,y,xy,e⟩ := pull h.1 ab
  have k : Two (sw a b ∘ (g ∘ f)) := e.symm ▸ split_cycle h xy
  obtain ⟨u,v,uv,r⟩ := pull k.1 cd
  obtain ⟨i,j,s,t⟩ := common_join (split_cycle hf uv) k
  refine ⟨_,s,?_⟩
  change Full (((sw c d ∘ (sw a b ∘ (g ∘ f))) ∘ sw u v) ∘ sw i j)
  rw [r]
  simpa [Function.comp_def] using t

/-- false denotes an even word, true an odd word. -/
inductive Word : Bool → (A → A) → Prop
  | nil : Word false id
  | cons {p g a b} : a ≠ b → Word p g → Word (!p) (sw a b ∘ g)

def HasPartner (g : A → A) := ∃ p, Full p ∧ Full (g ∘ p)

theorem partner {g f : A → A} (hg : Word false g) (hf : Full f) :
    ∃ p, Full p ∧ Full (g ∘ p) := by
  suffices ∀ {b : Bool} {k : A → A}, Word b k →
      if b then ∀ a c, a ≠ c → HasPartner (sw a c ∘ k) else HasPartner k from
    this hg
  intro b k w
  induction w with
  | nil => exact ⟨f,hf,hf⟩
  | @cons b k a c ac _ ih =>
    cases b with
    | true => exact ih a c ac
    | false =>
      change HasPartner k at ih
      obtain ⟨p,hp,hk⟩ := ih
      exact fun _ _ ne => absorb hp hk ac ne

open Equiv Equiv.Perm

/-- Relate the parity of a swap word to Mathlib's sign. -/
theorem word_sign [Fintype A] (g : Perm A) :
    ∃ b : Bool, Word b g ∧ sign g = if b then -1 else 1 := by
  induction g using swap_induction_on with
  | one => exact ⟨false,.nil,map_one _⟩
  | swap_mul g x y h ih =>
    obtain ⟨b,w,s⟩ := ih
    refine ⟨!b,?_,?_⟩
    · have eq : ⇑(Equiv.swap x y * g) = sw x y ∘ g := by
        funext z
        by_cases hx : g z = x
        · simp [hx]
        by_cases hy : g z = y
        · simp [hy]
        simp [sw,hx,hy,Equiv.swap_apply_of_ne_of_ne hx hy]
      rw [eq]
      exact .cons h w
    · rw [map_mul,sign_swap h,s]
      cases b <;> simp

omit [DecidableEq A] in
theorem full_cycle (f : Perm A) (h : Full f) : f.IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.mpr f.bijective,?_⟩
  intro x _ y _
  exact h.2 (f.SameCycle x) (fun _ hx => hx.apply_right) x y SameCycle.rfl

theorem rotate_full {m : ℕ} (hm : 1 < m) : Full (finRotate m) := by
  have moved (x : Fin m) : finRotate m x ≠ x := by
    obtain ⟨k, hk⟩ := exists_add_of_le (show 2 ≤ m from hm)
    rw [add_comm] at hk
    subst m
    simp
  refine ⟨(finRotate m).bijective,?_⟩
  intro P step x y hx
  obtain ⟨n,rfl⟩ := ((isCycle_finRotate_of_le hm).sameCycle (moved x) (moved y)).exists_nat_pow_eq
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ',Perm.mul_apply]; exact step _ ih

end CyclePartner

/-- A full-cycle right partner for every even permutation on Fin m. -/
theorem even_perm_cycle_partner :
    ∀ (m : Nat), 1 < m → ∀ g : Equiv.Perm (Fin m), Equiv.Perm.sign g = 1 →
      ∃ f : Equiv.Perm (Fin m), f.IsCycleOn Set.univ ∧ (g * f).IsCycleOn Set.univ := by
  intro m hm g hg
  obtain ⟨b,w,s⟩ := CyclePartner.word_sign g
  have hb : b = false := by
    cases b with
    | false => rfl
    | true => rw [hg] at s; exact False.elim ((by decide : (1 : ℤˣ) ≠ -1) s)
  subst b
  obtain ⟨p,hp,hgp⟩ := CyclePartner.partner w (CyclePartner.rotate_full hm)
  let f : Equiv.Perm (Fin m) := Equiv.ofBijective p hp.1
  exact ⟨f,CyclePartner.full_cycle f hp,CyclePartner.full_cycle (g * f) hgp⟩

#print axioms even_perm_cycle_partner
