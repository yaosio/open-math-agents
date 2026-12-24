import WordSwap
namespace SelectionProjection.Certificate
abbrev BitRoute:=List (ℕ×ℕ) -- (displacement, low mask)
def bitRouteMap : BitRoute → ℕ → ℕ
  | [],i=>i
  | (d,M)::xs,i=>bitRouteMap xs
      (if M.testBit i then d+i else if (M<<<d).testBit i then i-d else i)
def bitRouteWord (w : ℕ) : BitRoute → ℕ
  | []=>w
  | (d,M)::xs=>swapMasked (bitRouteWord w xs) M d

theorem bitRouteWord_bit (w : ℕ) (xs : BitRoute)
    (h:∀ p∈xs,p.2&&&(p.2<<<p.1)=0) (i : ℕ) :
    (bitRouteWord w xs).testBit i=w.testBit (bitRouteMap xs i) := by
  induction xs generalizing i with
  | nil=>rfl
  | cons p xs ih =>
    rcases p with ⟨d,M⟩
    have hd : ¬(M.testBit i=true ∧ (M<<<d).testBit i=true) := by
      intro ⟨ha,hb⟩
      have he:=(and_eq_zero_iff_bits _ _).mp (h _ List.mem_cons_self) _ ha
      rw [he] at hb
      contradiction
    rw [bitRouteWord,swapMasked_bit _ _ _ _ hd]
    unfold bitRouteMap
    cases ha:M.testBit i <;> cases hb:(M<<<d).testBit i <;>
      simp only [ha,hb,Bool.false_eq_true,if_false,if_true,
        ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))]

def transposeRoute : BitRoute :=
  [(15,0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa),
   (30,0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc),
   (60,0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0),
   (120,0xff00ff00ff00ff00ff00ff00ff00ff00)]
def transposeWord16 (w : ℕ) : ℕ := bitRouteWord w transposeRoute

set_option maxHeartbeats 100000000 in
theorem transposeRoute_idx : ∀ i j : Fin 16,
    bitRouteMap transposeRoute (16*i.val+j.val)=16*j.val+i.val := by decide +kernel

theorem transposeRoute_valid : ∀ p∈transposeRoute,p.2&&&(p.2<<<p.1)=0 := by
  intro p hp
  simp [transposeRoute] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide +kernel

theorem transposeWord16_bit (w : ℕ) (i j : Fin 16) :
    wordMatrix 16 (transposeWord16 w) i j=wordMatrix 16 w j i := by
  unfold wordMatrix transposeWord16
  rw [bitRouteWord_bit _ _ transposeRoute_valid,transposeRoute_idx]

theorem transposeWord_eq_dual {n : ℕ} (h:n≤16) (w : ℕ) :
    wordMatrix n (transposeWord16 w)=dual (wordMatrix n w) := by
  funext i j
  exact transposeWord16_bit w ⟨i.val,i.isLt.trans_le h⟩ ⟨j.val,j.isLt.trans_le h⟩

#print axioms transposeWord_eq_dual
end SelectionProjection.Certificate
