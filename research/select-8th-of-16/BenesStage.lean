import WordRect
namespace SelectionProjection.Certificate

def stageValid (S d : ℕ) : Prop :=
  0<d ∧ d<16 ∧ S &&& (S<<<d)=0 ∧ S<<<d<65536

instance (S d : ℕ) : Decidable (stageValid S d) := by
  unfold stageValid
  infer_instance

def stageMap (S d i : ℕ) : ℕ :=
  if S.testBit i then i+d else if (S<<<d).testBit i then i-d else i

theorem stageMap_bound {S d : ℕ} (h : stageValid S d) (i : Fin 16) :
    stageMap S d i.val<16 := by
  unfold stageMap
  split
  · rename_i hi
    by_contra! hge
    have hw : (S<<<d).testBit (i.val+d)=true := by
      rw [Nat.testBit_shiftLeft]
      have he : i.val+d-d=i.val := by omega
      have hle : d≤i.val+d := by omega
      simp [he,hle,hi]
    have hz : (S<<<d).testBit (i.val+d)=false :=
      Nat.testBit_lt_two_pow ((show S<<<d < (2:ℕ)^16 from h.2.2.2).trans_le (Nat.pow_le_pow_right (by decide) hge))
    rw [hz] at hw
    contradiction
  · split <;> omega

theorem stageMap_involutive {S d : ℕ} (h : stageValid S d) (i : Fin 16) :
    stageMap S d (stageMap S d i.val)=i.val := by
  have hd : ∀ j, S.testBit j=true → (S<<<d).testBit j=false :=
    (and_eq_zero_iff_bits _ _).mp h.2.2.1
  unfold stageMap
  cases hS:S.testBit i.val
  · cases hH:(S<<<d).testBit i.val
    · simp [hS,hH]
    · have h' := hH
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h'
      obtain ⟨hle,hi⟩:=h'
      simp [hS,hH,hi,Nat.sub_add_cancel hle]
  · have hh : (S<<<d).testBit (i.val+d)=true := by
      rw [Nat.testBit_shiftLeft]
      simp [show d≤i.val+d by omega,show i.val+d-d=i.val by omega,hS]
    have hn : S.testBit (i.val+d)=false := by
      cases he:S.testBit (i.val+d)
      · rfl
      · rw [hd _ he] at hh
        contradiction
    simp [hS,hn,hh]

def stagePerm {S d : ℕ} (h : stageValid S d) : Equiv.Perm (Fin 16) where
  toFun i:=⟨stageMap S d i.val,stageMap_bound h i⟩
  invFun i:=⟨stageMap S d i.val,stageMap_bound h i⟩
  left_inv i:=Fin.ext (stageMap_involutive h i)
  right_inv i:=Fin.ext (stageMap_involutive h i)

theorem full16_bit (i : Fin 16) : (65535:ℕ).testBit i.val=true := by
  have hh : ∀ i : Fin 16,(65535:ℕ).testBit i.val=true := by decide +kernel
  exact hh i

theorem rectRowShift_bit (S d : ℕ) (i j : Fin 16) :
    ((rectWord S 65535)<<<(16*d)).testBit (16*i.val+j.val) =
      (S<<<d).testBit i.val := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases hd:d≤i.val
  · have hdi : 16*d≤16*i.val+j.val := by omega
    let a : Fin 16 := ⟨i.val-d,by omega⟩
    have he : 16*i.val+j.val-16*d=16*a.val+j.val := by dsimp [a];omega
    rw [he,rectWord_bit S 65535 a j]
    simp [hd,hdi,a,full16_bit j]
  · have hdi : ¬16*d≤16*i.val+j.val := by omega
    simp [hd,hdi]

theorem rectColShift_bit {S d : ℕ} (h : stageValid S d) (i j : Fin 16) :
    ((rectWord 65535 S)<<<d).testBit (16*i.val+j.val) =
      (S<<<d).testBit j.val := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases hd:d≤j.val
  · have hdi : d≤16*i.val+j.val := by omega
    let a : Fin 16 := ⟨j.val-d,by omega⟩
    have he : 16*i.val+j.val-d=16*i.val+a.val := by dsimp [a];omega
    rw [he,rectWord_bit 65535 S i a]
    simp [hd,hdi,a,full16_bit i]
  · by_cases h0:i.val=0
    · simp [hd,h0]
    · have hd16:=h.2.1
      have hdi : d≤16*i.val+j.val := by omega
      let a : Fin 16 := ⟨i.val-1,by omega⟩
      let b : Fin 16 := ⟨16+j.val-d,by omega⟩
      have he : 16*i.val+j.val-d=16*a.val+b.val := by dsimp [a,b];omega
      rw [he,rectWord_bit 65535 S a b]
      have hz : (S<<<d).testBit (16+j.val)=false :=
        Nat.testBit_lt_two_pow ((show S<<<d < (2:ℕ)^16 from h.2.2.2).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_shiftLeft] at hz
      have hh : d≤16+j.val := by omega
      have hb : S.testBit b.val=false := by simpa [b,hh] using hz
      simp [hd,hdi,hb]

def benesStage (w S d : ℕ) : ℕ :=
  swapMasked (swapMasked w (rectWord 65535 S) d) (rectWord S 65535) (16*d)

theorem benesStage_bit {S d : ℕ} (h : stageValid S d) (w : ℕ) (i j : Fin 16) :
    wordMatrix 16 (benesStage w S d) i j =
      wordMatrix 16 w (stagePerm h i) (stagePerm h j) := by
  have hdisj : ∀ a, ¬(S.testBit a=true ∧ (S<<<d).testBit a=true) := by
    intro a ⟨ha,hb⟩
    have hz :=(and_eq_zero_iff_bits _ _).mp h.2.2.1 a ha
    rw [hz] at hb
    contradiction
  have hrow (w : ℕ) (i j : Fin 16) : wordMatrix 16
      (swapMasked w (rectWord S 65535) (16*d)) i j =
      wordMatrix 16 w (stagePerm h i) j := by
    unfold wordMatrix
    rw [swapMasked_bit]
    · rw [rectWord_bit,rectRowShift_bit]
      simp only [full16_bit j,Bool.and_true]
      change (if S.testBit i.val then w.testBit (16*d+(16*i.val+j.val))
        else if (S<<<d).testBit i.val then w.testBit (16*i.val+j.val-16*d)
        else w.testBit (16*i.val+j.val)) =
        w.testBit (16*stageMap S d i.val+j.val)
      unfold stageMap
      cases hs:S.testBit i.val
      · cases hh:(S<<<d).testBit i.val
        · simp [hs,hh]
        · have hh' := hh
          simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh'
          have hd : d≤i.val := hh'.1
          simp [hs,hh]
          congr 1
          omega
      · simp [hs]
        congr 1
        omega
    · rw [rectWord_bit,rectRowShift_bit]
      simpa [full16_bit j] using hdisj i.val
  have hcol (w : ℕ) (i j : Fin 16) : wordMatrix 16
      (swapMasked w (rectWord 65535 S) d) i j =
      wordMatrix 16 w i (stagePerm h j) := by
    unfold wordMatrix
    rw [swapMasked_bit]
    · rw [rectWord_bit,rectColShift_bit h]
      simp only [full16_bit i,Bool.true_and]
      change (if S.testBit j.val then w.testBit (d+(16*i.val+j.val))
        else if (S<<<d).testBit j.val then w.testBit (16*i.val+j.val-d)
        else w.testBit (16*i.val+j.val)) =
        w.testBit (16*i.val+stageMap S d j.val)
      unfold stageMap
      cases hs:S.testBit j.val
      · cases hh:(S<<<d).testBit j.val
        · simp [hs,hh]
        · have hh' := hh
          simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh'
          simp [hs,hh]
          congr 1
          omega
      · simp [hs]
        congr 1
        omega
    · rw [rectWord_bit,rectColShift_bit h]
      simpa [full16_bit i] using hdisj j.val
  unfold benesStage
  rw [hrow,hcol]

#print axioms benesStage_bit
end SelectionProjection.Certificate
