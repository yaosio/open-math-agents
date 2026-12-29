import PairOrientation
import RegularFactors
import Mathlib.Tactic

namespace PortFactors
open Equiv Finset
abbrev Port (n : Nat) := Fin n × Fin 3 × Bool
variable {n : Nat}

/-- Local involution pairing the six ports into three fixed pairs. -/
def A : Perm (Port n) where
  toFun x := (x.1,x.2.1,!x.2.2)
  invFun x := (x.1,x.2.1,!x.2.2)
  left_inv := by rintro ⟨v,i,o⟩; simp
  right_inv := by rintro ⟨v,i,o⟩; simp

lemma Ainv : Function.Involutive (A (n := n)) := by
  rintro ⟨v,i,o⟩; simp [A]
lemma Afree (x : Port n) : A x ≠ x := by
  rcases x with ⟨v,i,o⟩
  cases o <;> simp [A]

variable (B : Perm (Port n)) (hb : Function.Involutive B) (hfb : ∀ x, B x ≠ x)

include hb hfb in
/-- A fully paired collection of six ports at each vertex splits into three
permutation factors. Each local port is uniquely identified by its factor
and its outgoing/incoming orientation. Parallel edges and loops are allowed. -/
theorem factors :
    ∃ (c : Port n → Fin 3) (out : Port n → Bool) (P : Fin 3 → Perm (Fin n)),
      (∀ x, c (B x) = c x ∧ out (B x) = !out x) ∧
      (∀ x, out x = true → (B x).1 = P (c x) x.1) ∧
      ∀ x y, x.1 = y.1 → c x = c y → out x = out y → x = y := by
  classical
  letI : LinearOrder (Port n) := LinearOrder.lift' (Fintype.equivFin (Port n)) (Fintype.equivFin (Port n)).injective
  obtain ⟨o,oa,ob⟩ := PairOrientation.orient A B Ainv hb Afree hfb
  let U := univ.filter (fun x : Port n => o x = true)
  have memU (x : Port n) : x ∈ U ↔ o x = true := by simp [U]
  let pick (v : Fin n) (i : Fin 3) (b : Bool) : Port n :=
    (v,i,if o (v,i,true) = b then true else false)
  have pick_sign (v : Fin n) (i : Fin 3) (b : Bool) : o (pick v i b) = b := by
    have a := oa (v,i,true)
    change o (v,i,false) = !o (v,i,true) at a
    cases b <;> cases h : o (v,i,true) <;> simp [pick,h,a]
  have pick_unique (x : Port n) : pick x.1 x.2.1 (o x) = x := by
    rcases x with ⟨v,i,b⟩
    cases b
    · have a := oa (v,i,true)
      change o (v,i,false) = !o (v,i,true) at a
      cases h : o (v,i,true) <;> simp [pick,h,a]
    · simp [pick]
  have pick_inj (v : Fin n) (b : Bool) : Function.Injective (fun i => pick v i b) := by
    intro a d h
    exact congrArg (fun x : Port n => x.2.1) h
  have count (v : Fin n) (b : Bool) :
      (univ.filter (fun x : Port n => o x = b ∧ x.1 = v)).card = 3 := by
    have eq : univ.filter (fun x : Port n => o x = b ∧ x.1 = v) =
        univ.image (fun i : Fin 3 => pick v i b) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨hs,hv⟩
        refine ⟨x.2.1,?_⟩
        rw [← hv,← hs,pick_unique]
      · rintro ⟨i,rfl⟩
        exact ⟨pick_sign v i b,rfl⟩
    rw [eq, card_image_of_injective _ (pick_inj v b)]
    simp
  have out_count (v : Fin n) : (U.filter (fun x => x.1 = v)).card = 3 := by
    rw [show U.filter (fun x => x.1 = v) = univ.filter (fun x : Port n => o x = true ∧ x.1 = v) by
      ext x; simp [U]]
    exact count v true
  have in_count (v : Fin n) : (U.filter (fun x => (B x).1 = v)).card = 3 := by
    have eq : (U.filter (fun x => (B x).1 = v)).image B =
        univ.filter (fun x : Port n => o x = false ∧ x.1 = v) := by
      ext x
      simp only [mem_image,mem_filter,mem_univ,true_and,memU]
      constructor
      · rintro ⟨y,⟨hy,hv⟩,rfl⟩
        exact ⟨by simp [ob,hy],hv⟩
      · rintro ⟨hx,hv⟩
        exact ⟨B x,⟨by simp [ob,hx],by rw [hb x,hv]⟩,hb x⟩
    rw [← card_image_of_injective _ B.injective, eq]
    exact count v false
  obtain ⟨d,db,ds⟩ := RegularFactors.color (fun x : Port n => x.1)
    (fun x => (B x).1) U 3 out_count in_count
  have out_exists (v : Fin n) (f : Fin 3) :
      ∃ x : Port n, x ∈ U ∧ x.1 = v ∧ d x = f.val := by
    let S := U.filter (fun x => x.1 = v)
    have cardS : S.card = 3 := out_count v
    have inj : Set.InjOn d S := by
      intro a ha b hb eq
      by_contra ne
      exact ds a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne
        (Or.inl ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)) eq
    have image : S.image d = range 3 := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (db x (mem_filter.mp hx).1)
      · rw [card_image_of_injOn inj,cardS,card_range]
    have hf : f.val ∈ S.image d := by rw [image]; exact mem_range.mpr f.isLt
    obtain ⟨x,hx,hd⟩ := mem_image.mp hf
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,hd⟩
  choose e eu es ed using out_exists
  let q (f : Fin 3) (v : Fin n) := (B (e v f)).1
  have qinj (f : Fin 3) : Function.Injective (q f) := by
    intro v w eq
    have h : e v f = e w f := by
      by_contra ne
      exact ds _ (eu v f) _ (eu w f) ne (Or.inr eq) ((ed v f).trans (ed w f).symm)
    exact (es v f).symm.trans ((congrArg Prod.fst h).trans (es w f))
  let P (f : Fin 3) : Perm (Fin n) := Equiv.ofBijective (q f)
    ⟨qinj f,Finite.surjective_of_injective (qinj f)⟩
  let tail (x : Port n) := if o x then x else B x
  have tail_mem (x : Port n) : tail x ∈ U := by
    rw [memU]
    cases h : o x <;> simp [tail,h,ob]
  have same_tail (x : Port n) : tail (B x) = tail x := by
    cases h : o x <;> simp [tail,h,ob,hb x]
  let c (x : Port n) : Fin 3 := ⟨d (tail x),db _ (tail_mem x)⟩
  refine ⟨c,o,P,?_,?_,?_⟩
  · intro x
    exact ⟨Fin.ext (congrArg d (same_tail x)),ob x⟩
  · intro x hx
    have eq : e x.1 (c x) = x := by
      by_contra ne
      have dx : d x = (c x).val := by simp [c,tail,hx]
      exact ds _ (eu _ _) _ ((memU _).mpr hx) ne (Or.inl (es _ _))
        ((ed _ _).trans dx.symm)
    change (B x).1 = (B (e x.1 (c x))).1
    rw [eq]
  · intro x y same cc oo
    have dt : d (tail x) = d (tail y) := congrArg Fin.val cc
    have tt : tail x = tail y := by
      by_contra ne
      apply ds _ (tail_mem x) _ (tail_mem y) ne _ dt
      cases h : o x
      · have h' : o y = false := oo.symm.trans h
        exact Or.inr (by simp [tail,h,h',hb x,hb y,same])
      · have h' : o y = true := oo.symm.trans h
        exact Or.inl (by simp [tail,h,h',same])
    cases h : o x
    · have h' : o y = false := oo.symm.trans h
      exact B.injective (by simpa [tail,h,h'] using tt)
    · have h' : o y = true := oo.symm.trans h
      simpa [tail,h,h'] using tt

#print axioms factors
end PortFactors
