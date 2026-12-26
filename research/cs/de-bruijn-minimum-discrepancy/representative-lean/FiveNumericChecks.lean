import FiveTableChoice
import FiveRawKey
import GenericUniformSafe
import Mathlib.Tactic
namespace FiveNumericChecks
open FiveRegister FiveCanonical FiveFastKey FiveWordCode FiveFastDecode FiveRawKey
  FiveOrbitCertificate FiveTableChoice GenericFree GenericReservoirSafe
set_option maxHeartbeats 0

/-- A present-letter index or a pair of ordered predecessor/successor
indices suffices to certify the free condition. No quadratic search is
needed in the kernel, and provided indices are independently checked. -/
def checkFreeLetter (n x a e:Nat):Bool:=
  if e<n+1 then digit n 5 x e==a
  else
    let i:=(e-(n+1))%(n+1)
    let j:=(e-(n+1))/(n+1)
    (j<n+1) && (i<j) && (digit n 5 x i==(a+4)%5) &&
      (digit n 5 x j==(a+1)%5)

def freeCode (n x packed:Nat):Bool :=
  (List.range 5).all (fun a=>checkFreeLetter n x a ((packed / 256^a)%256))

theorem freeCode_sound {n x p:Nat} (h:freeCode n x p=true):
    Free (fastDecode n 5 x) :=by
  intro a ha
  have H:=List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  let e:Nat:=(p/256^a.val)%256
  change checkFreeLetter n x a.val e=true at H
  unfold checkFreeLetter at H
  by_cases he:e<n+1
  · rw [if_pos he,beq_iff_eq] at H
    exact False.elim (ha ⟨e,he⟩ (Fin.ext H))
  · rw [if_neg he] at H
    dsimp at H
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
    obtain ⟨⟨⟨hj,hij⟩,hp⟩,hq⟩:=H
    let i:Fin (n+1):=⟨(e-(n+1))%(n+1),Nat.mod_lt _ (by omega)⟩
    let j:Fin (n+1):=⟨(e-(n+1))/(n+1),hj⟩
    refine ⟨i,j,hij,?_,?_⟩
    · apply Fin.ext
      rw [Fin.val_sub]
      change digit n 5 x ((e-(n+1))%(n+1))=(4+a.val)%5
      simpa [Nat.add_comm] using hp
    · apply Fin.ext
      rw [Fin.val_add]
      exact hq

theorem freeCode_decode {n x p:Nat} (hx:x<5^(n+1)) (h:freeCode n x p=true):
    Free (decode n 5 x):=fastDecode_eq (by decide) hx ▸ freeCode_sound h

/-- Direct arithmetic key checks can be converted into the key
identities required by the abstract numbered-terminal theorem. -/
theorem rowKey_sound {n:Nat} (r:Row)
    (hw:r.word<5^(n+1)) (hk:r.key=rawKey n 5 r.word):
    r.key=fastKey (rep n r):=hk.trans (rawKey_decode (by decide) hw)

/-- All ordinary singleton/pair intervals suffice for a five-letter
safe buffer, since every length-three interval is complementary to a
length-two interval. -/
theorem safeFive {n:Nat} (s:State n) (z:Fin 5→Int)
    (hz:∀ a,0≤z a) (hm:(∑ a,z a)=5)
    (h1:∀ a,hist s a+z a≤n+1)
    (h2:∀ a,2≤(hist s a+z a)+(hist s (a+1)+z (a+1)) ∧
       (hist s a+z a)+(hist s (a+1)+z (a+1))≤n+3):
    Safe s z :=by
  classical
  have htotal:(∑ a:Fin 5,(hist s a+z a))=n+6:=by
    rw [Finset.sum_add_distrib,hist_total,hm]
    push_cast
    ring
  refine ⟨hz,hm,fun a=>⟨add_nonneg (hist_nonneg s a) (hz a),h1 a⟩,?_⟩
  intro a j hj hjk
  have J:j=2∨j=3:=by omega
  rcases J with rfl|rfl
  · have E:interval a 2={a,a+1}:=by
      ext b;fin_cases a <;> fin_cases b <;> decide
    have H:a≠a+1:=by fin_cases a <;> decide
    rw [E,Finset.sum_insert (by simp [H]),Finset.sum_singleton,Finset.card_insert_of_notMem (by simp [H]),Finset.card_singleton]
    push_cast
    have H:=h2 a
    omega
  · have E:interval a 3={a,a+1,a+2}:=by
      ext b;fin_cases a <;> fin_cases b <;> decide
    have H1:a≠a+1:=by fin_cases a <;> decide
    have H2:a≠a+2:=by fin_cases a <;> decide
    have H3:a+1≠a+2:=by fin_cases a <;> decide
    rw [E,Finset.sum_insert (by simp [H1,H2]),Finset.sum_insert (by simp [H3]),Finset.sum_singleton,
      Finset.card_insert_of_notMem (by simp [H1,H2]),Finset.card_insert_of_notMem (by simp [H3]),Finset.card_singleton]
    push_cast
    have hpair:=h2 (a+3)
    let f:Fin 5→Int:=fun b=>hist s b+z b
    have rot (b:Fin 5):f b+f (b+1)+f (b+2)+(f (b+3)+f ((b+3)+1))=∑ c,f c:=by
      rw [Fin.sum_univ_five]
      fin_cases b
      · change f 0+f 1+f 2+(f 3+f 4)=f 0+f 1+f 2+f 3+f 4;ring
      · change f 1+f 2+f 3+(f 4+f 0)=f 0+f 1+f 2+f 3+f 4;ring
      · change f 2+f 3+f 4+(f 0+f 1)=f 0+f 1+f 2+f 3+f 4;ring
      · change f 3+f 4+f 0+(f 1+f 2)=f 0+f 1+f 2+f 3+f 4;ring
      · change f 4+f 0+f 1+(f 2+f 3)=f 0+f 1+f 2+f 3+f 4;ring
    have ht:=rot a
    dsimp [f] at ht
    rw [htotal] at ht

    omega
end FiveNumericChecks
#print axioms FiveNumericChecks.freeCode_sound
#print axioms FiveNumericChecks.safeFive
