import OrbitRows9Finish
import OrbitCover9Finish
import FiveTableChoice
import Mathlib.Tactic
namespace OrbitRows9Sound
open FiveOrbitCertificate FiveNumericChecks FiveRawKey FiveFastKey FiveFastDecode FiveWordCode
  FiveTableChoice FiveRegister GenericFree GenericReservoirSafe ChunkedRange OrbitRows9
set_option maxHeartbeats 0

theorem facts (j:Nat) (hj:j<size):
    (row j).word<5^9 ∧ (row j).key=rawKey N 5 (row j).word ∧
    (j+1<size→(row j).key<(row (j+1)).key) ∧
    (row j).rank<total ∧ rankSel (row j).rank=j ∧
    (if (row j).kind=0 then (row j).key≠rawKey N 5 0
      else if (row j).kind≤25 then freeCode N (row j).word (freeW j)=true
      else True) := by
  have H:=checkRange_sound check 0 15038 allRow ⟨j,hj⟩
  simp only [Nat.zero_add,check, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at H
  obtain ⟨⟨⟨⟨⟨hw,hk⟩,hs⟩,hr⟩,hi⟩,hv⟩:=H
  refine ⟨hw,hk,?_,hr,hi,?_⟩
  · intro hh;rcases hs with hh'|hh';omega;exact hh'
  · by_cases H0:(row j).kind=0
    · simp only [H0,if_true] at hv ⊢
      exact bne_iff_ne.mp hv
    · by_cases H1:(row j).kind≤25
      · simpa only [if_neg H0,if_pos H1] using hv
      · simp [H0,H1]

theorem sorted (j:Nat) (h:j+1<size):(row j).key<(row (j+1)).key :=
  (facts j (by omega)).2.2.1 h

theorem hkey (j:Nat) (hj:j<size):(row j).key=fastKey (rep 8 (row j)) :=
  rowKey_sound _ (facts j hj).1 (facts j hj).2.1

noncomputable def D:Table 8:=tableOf 8 size row rankSel

theorem hinv:∀j<D.size,find D (rep 8 (D.row j))=some j :=
  inverse_of_sorted sorted hkey

theorem hRank:∀j<D.size,(D.row j).rank<total∧D.ranks (D.row j).rank=j :=by
  intro j hj
  exact ⟨(facts j hj).2.2.2.1,(facts j hj).2.2.2.2.1⟩

theorem hRanks:∀r<total,D.ranks r<D.size→(D.row (D.ranks r)).rank=r:=by
  intro r hr H
  have E:=checkRange_sound rankCheck 0 15044 allRank ⟨r,hr⟩
  simp only [Nat.zero_add,rankCheck,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at E
  rcases E with E|E
  · exact False.elim (by change rankSel r<size at H;omega)
  · exact E

theorem uniformSafe (j:Nat) (hj:j<size) (h:(row j).kind=0):
    ¬(F 8).SameCycle (fun _=>0) (rep 8 (row j)) :=by
  have E: (row j).key≠rawKey N 5 0:=by simpa [h] using (facts j hj).2.2.2.2.2
  intro H
  apply E
  change (row j).key=rawKey 8 5 0
  rw [hkey j hj,←(fastKey_iff (by decide:0<8)).2 H,rawKey_decode (by decide) (by decide:0<5^9)]
  congr
  rw [←fastDecode_eq (by decide) (by decide:0<5^9)]
  funext i;apply Fin.ext;simp [fastDecode]

theorem starSafe (j:Nat) (hj:j<size) (h0:(row j).kind≠0)
    (h1:(row j).kind≤25):Free (rep 8 (row j)):=by
  have H:freeCode N (row j).word (freeW j)=true:=by
    simpa [h0,h1] using (facts j hj).2.2.2.2.2
  exact freeCode_decode (facts j hj).1 H

/-- The checked ternary coverage file implies the abstract coverage
premise once its 13 core keys are verified. Ordinary rows use the
actual sorted representative table, with no runtime hash search. -/
theorem coverage (A:Core 8)
    (stable:∀x,F 8 x∈C A↔x∈C A)
    (coreKeys:∀j<13,∃ s∈C A,fastKey s=OrbitWitness9.keyAt (size+j)):
    ∀w<3^9,containsB A D (decode 8 3 w)=true:=by
  intro w hw
  have H:=checkRange_sound OrbitWitness9.cover 0 19683 OrbitWitness9.allCoverage ⟨w,hw⟩
  simp only [Nat.zero_add,OrbitWitness9.cover,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
  let j:=OrbitWitness9.witnessAt w
  have hj:j<15051:=H.1
  have hk:OrbitWitness9.keyAt j=fastKey (decode 8 3 w):=H.2.trans (rawKey_decode (by decide) hw)
  by_cases h:j<size
  · have W:find D (decode 8 3 w)=some j:=witnessOrd (by decide) A D hkey hinv h hk
    simp [containsB,W]
  · have B:j-size<13:=by have :size=15038:=rfl; omega
    obtain ⟨s,hs,E⟩:=coreKeys (j-size) B
    have E':size+(j-size)=j:=by omega
    rw [E'] at E
    have S0:=witnessCore (by decide) A stable hs (E.trans hk)
    simp [containsB,(mem_C A _).1 S0]
end OrbitRows9Sound
#print axioms OrbitRows9Sound.coverage
#print axioms OrbitRows9Sound.starSafe
