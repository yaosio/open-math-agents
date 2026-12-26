import QuaternaryConnectivity
namespace QuaternarySmallConnectivity
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryFixed QuaternaryConnectivity
set_option maxHeartbeats 0
theorem walk_to_proper_of_dense {n:Nat} (hn:4≤n) (s:State n) (H:5≤(supp (delta s)).card) :
    ∃ t,Proper t∧Walk (QuaternarySevenCore.spec n (by omega)) s t := by
  classical
  induction M:n+1-(supp (delta s)).card using Nat.strong_induction_on generalizing s with
  | h M ih =>
    by_cases P:Proper s
    · exact ⟨s,P,Walk.refl _⟩
    · have Z:∃ i,delta s i=0:=by simpa [Proper,not_forall,not_not] using P
      obtain ⟨i,hi⟩:=Z
      obtain ⟨e,he1,he2⟩:=two_good (delta s i) (delta s (i+1))
      let t:=setAt s i (s i+e)
      have E:t=changeAt s i e:=by rw [show t=setAt s i (s i+e) from rfl,set_change];congr 1;abel
      have I:delta t=editAt (delta s) i e:=by rw [E,delta_edit (by omega)]
      have hc:(supp (delta s)).card<(supp (delta t)).card:=by rw [I];exact support_edit_inc (by omega) _ _ _ hi he1 he2
      have ht:5≤(supp (delta t)).card:=by omega
      have hN:(supp (delta t)).card≤n+1:=by
        have J:=Finset.card_le_card (Finset.subset_univ (supp (delta t)))
        simpa using J
      obtain ⟨u,hu,Hwalk⟩:=ih _ (by omega) t ht rfl
      refine ⟨u,hu,walk_trans (Walk.step i (s i+e) (Walk.refl _) (outside_dense (by omega) H) (outside_dense (by omega) ht)) Hwalk⟩


end QuaternarySmallConnectivity
#print axioms QuaternarySmallConnectivity.walk_to_proper_of_dense
