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

#print axioms mask_bit
#print axioms rank_comp
end FamilyMask
