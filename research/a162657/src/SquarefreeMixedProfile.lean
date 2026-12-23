import A162657SquarefreeProfileClass
namespace SquarefreeMixedProfile
open A162657SquarefreeProfileClass Finset
open scoped BigOperators
set_option maxHeartbeats 6000000

def res (p j : ℕ) : ℕ := if j=0 then 1 else p^j-1

theorem res_coprime {p j:ℕ} (hp:p.Prime) : (res p j).Coprime (p^(j+1)) := by
  by_cases h:j=0
  · simp [res,h]
  · rw [res,if_neg h]
    exact ((coprime_predecessor (p^j) (pow_pos hp.pos _)).coprime_dvd_right
      (by simpa using pow_dvd_pow p (show 1≤j by omega))).pow_right _

theorem mixed_crt {P:Finset ℕ} (hP:PrimeSet P) (j:ℕ→ℕ) :
    ∃ x:ℕ,x.Coprime (PowProd P (fun p=>j p+1)) ∧
      ∀ p∈P,x≡res p (j p) [MOD p^(j p+1)] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1,by simp [PowProd],by simp⟩
  | @insert p S hpS ih =>
    have hp:=hP p (mem_insert_self _ _)
    have hPS:PrimeSet S:=fun q hq=>hP q (mem_insert_of_mem hq)
    obtain ⟨x,hx,hX⟩:=ih hPS
    let D:=PowProd S (fun p=>j p+1)
    have hD:p.Coprime D:=by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hp (hPS q hq)).mpr (fun he=>hpS (he ▸ hq))).pow_right _
    let y:=Nat.chineseRemainder (hD.pow_left (j p+1)) (res p (j p)) x
    have hY: y.val.Coprime (p^(j p+1)*D):=
      (coprime_modEq y.prop.1 (res_coprime (j:=j p) hp)).mul_right (coprime_modEq y.prop.2 hx)
    refine ⟨y.val,by simpa [D,PowProd,prod_insert hpS] using hY,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact y.prop.1
    · exact (y.prop.2.of_dvd (dvd_prod_of_mem _ hq)).trans (hX q hq)

theorem exact_mixed {p r j:ℕ} (hp:p.Prime) (hZero:j=0→p≠2)
    (h:r≡res p j [MOD p^(j+1)]) : v p (r+1)=j := by
  by_cases hj:j=0
  · subst j
    have h': r≡1 [MOD p]:=by simpa [res] using h
    have h2:=h'.add (Nat.ModEq.refl 1)
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hx:p∣2:=Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact (hZero rfl) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hx)
  · apply token_weight_from_mod hp (by omega)
    simpa [res,hj] using h

/-- Both positive and zero exact charges may be prescribed at an arbitrary
finite prime set. Zero is allowed precisely at odd primes. A compatible
prime return gate may simultaneously be prescribed. -/
theorem mixed_class {P:Finset ℕ} (hP:PrimeSet P) {d:ℕ} (hd:d.Prime)
    (j:ℕ→ℕ) (hZero:∀p∈P,j p=0→p≠2)
    (hGate:d∈P→d≠2→j d=0) :
    ∃ M a:ℕ,0<M ∧ a.Coprime M ∧ ∀ r:ℕ,0<r→ r ≡ a [MOD M]→
      d∣r-1 ∧ ∀ p∈P,v p (r+1)=j p := by
  classical
  let T:=insert d P
  let k:=fun p:ℕ=>if p∈P then j p else if p=2 then 1 else 0
  have hT:PrimeSet T:=by intro p hp;rcases mem_insert.mp hp with rfl|hp;exact hd;exact hP p hp
  have hK:∀p∈T,k p=0→p≠2:=by
    intro p hp hz
    by_cases h:p∈P
    · exact hZero p h (by simpa [k,h] using hz)
    · intro he;subst p;simp [k,h] at hz
  have hdmem:d∈T:=mem_insert_self _ _
  have hdK:d≠2→k d=0:=by
    intro h
    by_cases hp:d∈P
    · simp [k,hp,hGate hp h]
    · simp [k,hp,h]
  obtain ⟨a,ha,hA⟩:=mixed_crt hT k
  let M:=PowProd T (fun p=>k p+1)
  refine ⟨M,a,pow_prod_pos hT _,ha,?_⟩
  intro r hr hR
  have hv (p:ℕ) (hp:p∈T):v p (r+1)=k p:=
    exact_mixed (hT p hp) (hK p hp) ((hR.of_dvd (dvd_prod_of_mem _ hp)).trans (hA p hp))
  refine ⟨?_,fun p hp=>by simpa [k,hp] using hv p (mem_insert_of_mem hp)⟩
  by_cases hd2:d=2
  · subst d
    have hPos:0<k 2:=by by_contra! h;exact hK 2 hdmem (by omega) rfl
    have hDv:2∣r+1:=Nat.prime_two.dvd_iff_one_le_factorization (by omega) |>.mpr (by change 1≤v 2 (r+1); rw [hv 2 hdmem];omega)
    omega
  · have hD:=((hR.of_dvd (dvd_prod_of_mem _ hdmem)).trans (hA d hdmem))
    have hD':r≡1 [MOD d]:=by simpa [res,hdK hd2] using hD
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.sub (by omega) (le_refl 1) hD' (Nat.ModEq.refl 1))

theorem large_mixed {P:Finset ℕ} (hP:PrimeSet P) {d:ℕ} (hd:d.Prime)
    (j:ℕ→ℕ) (hZero:∀p∈P,j p=0→p≠2) (hGate:d∈P→d≠2→j d=0) (B:ℕ) :
    ∃ r>B,r.Prime ∧ (∀p∈P,p<r) ∧ (∀p∈P,v p (r+1)=j p) ∧
      ∃a:ℕ,a.Coprime r ∧ ∀q:ℕ,1≤q→ q ≡ a [MOD r]→ r ∣ G q d := by
  obtain ⟨M,a,hM,ha,hA⟩:=mixed_class hP hd j hZero hGate
  obtain ⟨r,hrB,hr,hrMod⟩:=Nat.forall_exists_prime_gt_and_modEq (B+P.sup id+d) hM.ne' ha
  obtain ⟨hD,hV⟩:=hA r hr.pos hrMod
  refine ⟨r,by omega,hr,?_,hV,exists_gate_residue hr hd.one_lt hD⟩
  intro p hp
  have hle:p≤P.sup id:=le_sup (f:=id) hp
  omega

#print axioms mixed_class
#print axioms large_mixed
end SquarefreeMixedProfile
