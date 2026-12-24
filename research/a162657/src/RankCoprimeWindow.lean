import RevisitShortNeutral
namespace RankCoprimeWindow
open Finset
set_option maxHeartbeats 9000000

/-- In any positive-length window of the indicated rank-only
size, one can avoid every prime in a finite set of at most k
primes, regardless of their actual sizes.
Small primes are avoided simultaneously by factorial spacing;
each large prime rules out at most one of k+1 candidates. -/
theorem exists_offset (S:Finset ℕ) (hS:∀r∈S,r.Prime)
    {k:ℕ} (hCard:S.card≤k) (h:ℕ):
    ∃t:ℕ,0<t∧t≤(k+1)*(k+1).factorial+1∧∀r∈S,¬r∣h+t:=by
  classical
  let F:=(k+1).factorial
  have hF:0<F:=Nat.factorial_pos _
  let Q:=h/F+1
  let x (j:ℕ):ℕ:=(Q+j)*F+1
  have hXpos (j:ℕ):h<x j:=by
    have hRem:=Nat.mod_lt h hF
    have hDecomp:=Nat.div_add_mod h F
    unfold x Q
    rw [Nat.add_mul,Nat.add_mul,one_mul,mul_comm (h/F) F]
    omega
  have hXupper {j:ℕ} (hj:j≤k):x j-h≤(k+1)*F+1:=by
    have hDecomp:=Nat.div_add_mod h F
    have hJ:j*F≤k*F:=Nat.mul_le_mul_right F hj
    unfold x Q
    rw [Nat.add_mul,Nat.add_mul,one_mul,mul_comm (h/F) F,show (k+1)*F=k*F+F by ring]
    omega
  have hSmall {r j:ℕ} (hr:r.Prime) (hLe:r≤k+1):¬r∣x j:=by
    intro hD
    have hrF:r∣F:=Nat.dvd_factorial hr.pos hLe
    have hrProd:r∣(Q+j)*F:=dvd_mul_of_dvd_right hrF _
    have hh:=Nat.dvd_sub hD hrProd
    unfold x at hh
    have hOne:r∣1:=by simpa using hh
    exact hr.not_dvd_one hOne
  have hUnique {r i j:ℕ} (hr:r.Prime) (hi:i≤k) (hj:j≤k)
      (hri:r∣x i) (hrj:r∣x j):i=j:=by
    have hBig:k+1<r:=by by_contra! hh;exact hSmall hr hh hri
    have hNo:¬r∣F:=fun hd=>(not_le_of_gt hBig) (hr.dvd_factorial.mp hd)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hD:r∣x j-x i:=Nat.dvd_sub hrj hri
      have he:x j-x i=(j-i)*F:=by
        apply Nat.sub_eq_of_eq_add
        unfold x
        have hji:j-i+i=j:=by omega
        calc
          _=((Q+i)+(j-i))*F+1:=by congr 2;omega
          _=(j-i)*F+((Q+i)*F+1):=by ring
      rw [he] at hD
      have hd:= (hr.dvd_mul.mp hD).resolve_right hNo
      have hLe:=Nat.le_of_dvd (by omega: 0 < j-i) hd
      omega
    · have hD:r∣x i-x j:=Nat.dvd_sub hri hrj
      have he:x i-x j=(i-j)*F:=by
        apply Nat.sub_eq_of_eq_add
        unfold x
        calc
          _=((Q+j)+(i-j))*F+1:=by congr 2;omega
          _=(i-j)*F+((Q+j)*F+1):=by ring
      rw [he] at hD
      have hd:= (hr.dvd_mul.mp hD).resolve_right hNo
      have hLe:=Nat.le_of_dvd (by omega: 0 < i-j) hd
      omega
  have hExists:∃j:ℕ,j≤k∧∀r∈S,¬r∣x j:=by
    by_contra! hNo
    have hEvery:∀ j : ℕ, ∃ r : ℕ, j≤k → r∈S ∧ r∣x j:=by
      intro j
      by_cases hj:j≤k
      · obtain ⟨r,hr,hD⟩:=hNo j hj
        exact ⟨r,fun _=>⟨hr,hD⟩⟩
      · exact ⟨1,fun h=>False.elim (hj h)⟩
    choose f hf using hEvery
    have hMaps:Set.MapsTo f (↑(range (k+1)):Set ℕ) ↑S:=fun j hj=>(hf j (by have hh:=mem_range.mp hj;omega)).1
    have hInj:Set.InjOn f (↑(range (k+1)):Set ℕ):=by
      intro i hi j hj he
      have hi':i≤k:=by have hh:=mem_range.mp hi;omega
      have hj':j≤k:=by have hh:=mem_range.mp hj;omega
      have hri: f i∣x i:=(hf i hi').2
      have hrj: f i∣x j:=by rw [he];exact (hf j hj').2
      exact hUnique (hS (f i) (hf i hi').1) hi' hj' hri hrj
    have hBound:=card_le_card_of_injOn f hMaps hInj
    rw [card_range] at hBound
    omega
  obtain ⟨j,hj,hAvoid⟩:=hExists
  let t:=x j-h
  refine ⟨t,by unfold t;have hh:=hXpos j;omega, hXupper hj,?_⟩
  intro r hr
  have he:h+t=x j:=by unfold t;have hh:=hXpos j;omega
  rw [he];exact hAvoid r hr

#print axioms exists_offset
end RankCoprimeWindow
