import Mathlib.Tactic
namespace FamilyMask

def repeatBlock (x q : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => 2^q * repeatBlock x q n + x

lemma repeatBlock_lt (x q n : ℕ) (hx : x < 2^q) : repeatBlock x q n < 2^(q*n) := by
 induction n with
 | zero => simp [repeatBlock]
 | succ n ih =>
   rw [repeatBlock,Nat.mul_succ,pow_add]
   calc
     2^q * repeatBlock x q n+x < 2^q*(repeatBlock x q n+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
     _ ≤ 2^q*2^(q*n) := Nat.mul_le_mul_left _ (by omega)
     _ = 2^(q*n)*2^q := Nat.mul_comm _ _

lemma repeatBlock_bit (x q n j i : ℕ) (hx : x<2^q) (hi : i<q) (hj : j<n) :
 (repeatBlock x q n).testBit (q*j+i) = x.testBit i := by
 induction j generalizing n with
 | zero =>
   cases n with
   | zero => omega
   | succ n => simp only [repeatBlock,Nat.mul_zero,zero_add,Nat.testBit_two_pow_mul_add _ hx,if_pos hi]
 | succ j ih =>
   cases n with
   | zero => omega
   | succ n =>
     rw [repeatBlock,Nat.testBit_two_pow_mul_add _ hx,Nat.mul_succ]
     have hge : ¬ q*j+q+i<q := by omega
     rw [if_neg hge]
     have heq : q*j+q+i-q=q*j+i := by omega
     rw [heq]
     exact ih n (by omega)

abbrev Box := List (ℕ×ℕ)
def extent : Box → ℕ
 | [] => 1
 | (r,_)::bs => r*extent bs

def rank : Box → List ℕ → ℕ
 | (r,a)::bs,b::cs => b*extent bs+rank bs cs
 | _,_ => 0

def alphaRank : Box → ℕ
 | [] => 0
 | (_,a)::bs => a*extent bs+alphaRank bs

def comp : Box → List ℕ → List ℕ
 | (_,a)::bs,b::cs => (a-b)::comp bs cs
 | _,_ => []

def Inside : Box → List ℕ → Prop
 | [],[] => True
 | (r,a)::bs,b::cs => b≤a ∧ a<r ∧ Inside bs cs
 | _,_ => False

def mask (w : ℕ) : Box → ℕ
 | [] => 2^w
 | (_,a)::bs => repeatBlock (mask w bs) ((w+1)*extent bs) (a+1)

lemma rank_lt {bs : Box} {cs : List ℕ} (h : Inside bs cs) : rank bs cs < extent bs := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,rank,extent]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     have hlt := ih ht
     simp only [rank,extent]
     calc
       b*extent bs+rank bs cs < b*extent bs+extent bs := Nat.add_lt_add_left hlt _
       _ = (b+1)*extent bs := by ring
       _ ≤ r*extent bs := Nat.mul_le_mul_right _ (by omega)

lemma mask_lt (w : ℕ) {bs : Box} {cs : List ℕ} (h : Inside bs cs) :
 mask w bs < 2^((w+1)*extent bs) := by
 induction bs generalizing cs with
 | nil => simp only [mask,extent,Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) (by omega)
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨_,har,ht⟩ := h
     simp only [mask,extent]
     refine (repeatBlock_lt _ _ _ (ih ht)).trans_le ?_
     apply Nat.pow_le_pow_right (by decide)
     calc
       ((w+1)*extent bs)*(a+1) ≤ ((w+1)*extent bs)*r := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring

theorem mask_bit (w : ℕ) {bs : Box} {cs : List ℕ} (h : Inside bs cs) :
 (mask w bs).testBit ((w+1)*rank bs cs+w)=true := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,mask,rank,Nat.testBit_two_pow]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     have hlt := rank_lt ht
     have hidx : (w+1)*rank bs cs+w < (w+1)*extent bs := by
       have hle := Nat.mul_le_mul_left (w+1) (show rank bs cs+1≤extent bs from by omega)
       rw [Nat.mul_add,Nat.mul_one] at hle
       omega
     simp only [mask,rank]
     rw [show (w+1)*(b*extent bs+rank bs cs)+w = ((w+1)*extent bs)*b+((w+1)*rank bs cs+w) by ring]
     rw [repeatBlock_bit _ _ _ _ _ (mask_lt w ht) hidx (by omega)]
     exact ih ht

lemma comp_inside {bs : Box} {cs : List ℕ} (h : Inside bs cs) : Inside bs (comp bs cs) := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,comp]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     exact ⟨by omega,har,ih ht⟩

lemma rank_comp {bs : Box} {cs : List ℕ} (h : Inside bs cs) : rank bs cs+rank bs (comp bs cs)=alphaRank bs := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,rank,comp,alphaRank]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     have hsum := ih ht
     simp only [rank,comp,alphaRank]
     calc
       b*extent bs+rank bs cs+((a-b)*extent bs+rank bs (comp bs cs)) =
         (b+(a-b))*extent bs+(rank bs cs+rank bs (comp bs cs)) := by ring
       _ = _ := by rw [hsum,Nat.add_sub_of_le hba]

end FamilyMask
namespace FamilyFactor
open FamilyMask

structure Dim where
  p : ℕ
  r : ℕ
  a : ℕ
  w : ℕ

def box (ds : List Dim) : Box := ds.map fun d => (d.r,d.a)
def alpha (ds : List Dim) : List ℕ := ds.map Dim.a

def value : List Dim → List ℕ → ℕ
 | d::ds,b::bs => d.p^b*value ds bs
 | _,_ => 1

def weight : List Dim → List ℕ → ℕ
 | d::ds,b::bs => d.w*b+weight ds bs
 | _,_ => 0

def Valid (ds : List Dim) : Prop := ∀ d∈ds, Nat.Prime d.p ∧ d.a<d.r

lemma alpha_inside {ds : List Dim} (h : Valid ds) : Inside (box ds) (alpha ds) := by
 induction ds with
 | nil => trivial
 | cons d ds ih =>
   exact ⟨le_rfl,(h d (by simp)).2,ih (fun x hx => h x (by simp [hx]))⟩

lemma divisor_inside {ds : List Dim} (h : Valid ds) {x : ℕ} (hx : x ∣ value ds (alpha ds)) :
    ∃ bs, Inside (box ds) bs ∧ value ds bs=x := by
 induction ds generalizing x with
 | nil =>
   have hx1 : x=1 := Nat.dvd_one.mp hx
   exact ⟨[],trivial,hx1.symm⟩
 | cons d ds ih =>
   have hd := h d (by simp)
   change x ∣ d.p^d.a*value ds (alpha ds) at hx
   obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hx
   obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hd.1).mp hu
   obtain ⟨cs,hcs,he⟩ := ih (fun z hz => h z (by simp [hz])) hv
   exact ⟨b::cs,⟨hb,hd.2,hcs⟩,by simp [value,he]⟩

lemma value_comp {ds : List Dim} {bs : List ℕ} (h : Inside (box ds) bs) :
    value ds bs*value ds (comp (box ds) bs)=value ds (alpha ds) := by
 induction ds generalizing bs with
 | nil => cases bs <;> simp_all [box,Inside,value,comp,alpha]
 | cons d ds ih =>
   cases bs with
   | nil => simp [box,Inside] at h
   | cons b bs =>
     obtain ⟨hb,_,ht⟩ := h
     change (d.p^b*value ds bs)*(d.p^(d.a-b)*value ds (comp (box ds) bs)) = d.p^d.a*value ds (alpha ds)
     calc
       _ = (d.p^b*d.p^(d.a-b))*(value ds bs*value ds (comp (box ds) bs)) := by ring
       _ = _ := by rw [←pow_add,Nat.add_sub_of_le hb,ih ht]

lemma weight_comp {ds : List Dim} {bs : List ℕ} (h : Inside (box ds) bs) :
    weight ds bs+weight ds (comp (box ds) bs)=weight ds (alpha ds) := by
 induction ds generalizing bs with
 | nil => cases bs <;> simp_all [box,Inside,weight,comp,alpha]
 | cons d ds ih =>
   cases bs with
   | nil => simp [box,Inside] at h
   | cons b bs =>
     obtain ⟨hb,_,ht⟩ := h
     change (d.w*b+weight ds bs)+(d.w*(d.a-b)+weight ds (comp (box ds) bs))=d.w*d.a+weight ds (alpha ds)
     calc
       _ = d.w*(b+(d.a-b))+(weight ds bs+weight ds (comp (box ds) bs)) := by ring
       _ = _ := by rw [Nat.add_sub_of_le hb,ih ht]

lemma rank_zero_value_one {ds : List Dim} {bs : List ℕ} (h : Inside (box ds) bs)
    (hz : rank (box ds) bs=0) : value ds bs=1 := by
 induction ds generalizing bs with
 | nil => rfl
 | cons d ds ih =>
   cases bs with
   | nil => simp [box,Inside] at h
   | cons b bs =>
     obtain ⟨hb,hr,ht⟩ := h
     have hext : 0<extent (box ds) := by exact Nat.lt_of_le_of_lt (Nat.zero_le _) (rank_lt ht)
     change b*extent (box ds)+rank (box ds) bs=0 at hz
     have hm : b*extent (box ds)=0 := by omega
     have hb0 : b=0 := (Nat.mul_eq_zero.mp hm).resolve_right (by omega)
     have hbr : rank (box ds) bs=0 := by omega
     simp [value,hb0,ih ht hbr]

def decode : Box → ℕ → List ℕ
 | [] , _ => []
 | _::bs,i => i/extent bs :: decode bs (i%extent bs)

lemma decode_rank {bs : Box} {cs : List ℕ} (h : Inside bs cs) : decode bs (rank bs cs)=cs := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [decode,Inside]
 | cons d bs ih =>
   rcases d with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨_,_,ht⟩ := h
     have hh:=rank_lt ht
     simp only [decode,rank]
     rw [Nat.mul_comm b, Nat.mul_add_div (by omega),Nat.div_eq_of_lt hh,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hh,ih ht]

lemma alphaRank_eq (ds : List Dim) : rank (box ds) (alpha ds)=alphaRank (box ds) := by
 induction ds with
 | nil => rfl
 | cons d ds ih =>
   change d.a*extent (box ds)+rank (box ds) (alpha ds)=d.a*extent (box ds)+alphaRank (box ds)
   rw [ih]

/-- Every proper factor pair of a given box value has complementary, strictly interior ranks. -/
theorem proper_factor_pair {ds : List Dim} (h : Valid ds) {x y : ℕ}
    (hx : 1<x) (hy : 1<y) (hm : x*y=value ds (alpha ds)) :
    ∃ bs, Inside (box ds) bs ∧ value ds bs=x ∧ value ds (comp (box ds) bs)=y ∧
      0<rank (box ds) bs ∧ rank (box ds) bs<alphaRank (box ds) := by
  obtain ⟨bs,hbs,hxval⟩ := divisor_inside h ⟨y,hm.symm⟩
  have hc := value_comp hbs
  rw [hxval,←hm] at hc
  have hyval : value ds (comp (box ds) bs)=y := Nat.eq_of_mul_eq_mul_left (by omega) hc
  have hpos : 0<rank (box ds) bs := by
    by_contra! h0
    have hh:=rank_zero_value_one hbs (by omega)
    omega
  have hcpos : 0<rank (box ds) (comp (box ds) bs) := by
    by_contra! h0
    have hh:=rank_zero_value_one (comp_inside hbs) (by omega)
    omega
  have hsum:=rank_comp hbs
  exact ⟨bs,hbs,hxval,hyval,hpos,by omega⟩

#print axioms proper_factor_pair
#print axioms weight_comp
#print axioms decode_rank
end FamilyFactor
