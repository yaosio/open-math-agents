import QuaternaryFixed
import QuaternaryDelta
namespace QuaternaryEditReach
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryFixed QuaternaryDelta
set_option maxHeartbeats 0

def changeAt {n:Nat} (s:State n) (i:Fin (n+1)) (e:Fin 4):State n :=
  fun j=>if j=i then s j+e else s j

theorem change_rotate {n:Nat} (s:State n) (i:Fin (n+1)) (e:Fin 4):
    (F n^i.val) (changeAt s i e)=changeHead ((F n^i.val) s) e := by
  funext j
  rw [change_index]
  rw [pow_index _ _ (by have H:=i.isLt;omega),pow_index _ _ (by have H:=i.isLt;omega)]
  by_cases H:j.val+i.val<n+1
  · rw [dif_pos H,dif_pos H]
    have E:(⟨j.val+i.val,H⟩:Fin (n+1))=i ↔ j.val=0 := by
      constructor
      · intro h; have J:=congrArg Fin.val h; change j.val+i.val=i.val at J;omega
      · intro h;apply Fin.ext;simp [h]
    simp only [changeAt,E]
  · rw [dif_neg H,dif_neg H]
    have E:(⟨j.val+i.val-(n+1),by have hi:=j.isLt;omega⟩:Fin (n+1))≠i:=by
      intro h
      have K:=congrArg Fin.val h
      simp at K
      have J:=j.isLt
      omega
    have J:j.val≠0:=by intro h;have K:=i.isLt;omega
    simp [changeAt,E,J]

theorem same_depth_of_stable {n:Nat} {D:CoreSpec n} {d:State n→Fin 4}
    (hd:∀ x∉D.core,d (F n x)=d x) {x y:State n}
    (hx:x∉D.core) (h:(F n).SameCycle x y) : d x=d y := by
  exact BinaryJoin.cycle_reach (BinaryGreedy.orbit_cycle (F n) x) (fun z=>d x=d z) (fun z hz hz' => by
    have H:z∉D.core:=fun H=>hx ((same_mem D.stable ((BinaryGreedy.mem_orbit _ _ _).1 hz)).2 H)
    rw [hd z H]; exact hz')
      x (BinaryGreedy.orbit_mem _ _) y ((BinaryGreedy.mem_orbit _ _ _).2 h) rfl

theorem reach_head {n:Nat} {D:CoreSpec n} {d:State n→Fin 4}
    (hd:∀ x∉D.core,d (F n x)=d x)
    {x:State n} {e:Fin 4} (hx:x∉D.core) (hy:changeHead x e∉D.core)
    (hm:d x-d (changeHead x e)=e) (R:Reach D d x) : Reach D d (changeHead x e) := by
  let v:=changeHead x e
  let t:=d v-(head x+1)
  let a:=translateQ x t
  let b:=translateQ v t
  have hxa: (F n).SameCycle x a:=translate_cycle x t
  have hvb: (F n).SameCycle v b:=translate_cycle v t
  have da:d a=d x:=(same_depth_of_stable hd hx hxa).symm
  have db:d b=d v:=(same_depth_of_stable hd hy hvb).symm
  have E:head a+1=d v:=by
    change head x+(d v-(head x+1))+1=d v
    abel
  have P:partner d a=b:=by
    unfold partner
    rw [E,da,hm,translate_comm]
  have H:d (partner d a)=head a+1:=by rw [P,db,E]
  have Rb:=Reach.attach (Reach.orbit R hxa) H
  rw [P] at Rb
  exact Reach.orbit Rb hvb.symm

theorem reach_change {n:Nat} {D:CoreSpec n} {d:State n→Fin 4}
    (hd:∀ x∉D.core,d (F n x)=d x)
    {x:State n} {i:Fin (n+1)} {e:Fin 4} (hx:x∉D.core) (hy:changeAt x i e∉D.core)
    (hm:d x-d (changeAt x i e)=e) (R:Reach D d x) : Reach D d (changeAt x i e) := by
  let u:=(F n^i.val) x
  let v:=(F n^i.val) (changeAt x i e)
  have hu:(F n).SameCycle x u:=SameCycle.rfl.pow_right
  have hv:(F n).SameCycle (changeAt x i e) v:=SameCycle.rfl.pow_right
  have E:v=changeHead u e:=change_rotate x i e
  have hc:u∉D.core:=fun h=>hx ((same_mem D.stable hu).2 h)
  have hd':v∉D.core:=fun h=>hy ((same_mem D.stable hv).2 h)
  have hcu:d u=d x:=(same_depth_of_stable hd hx hu).symm
  have hcv:d v=d (changeAt x i e):=(same_depth_of_stable hd hy hv).symm
  have H:d u-d v=e:=by rw [hcu,hcv,hm]
  rw [E] at hd' H
  have J:=reach_head hd hc hd' H (Reach.orbit R hu)
  rw [←E] at J
  exact Reach.orbit J hv.symm

theorem close_change {n:Nat} {D:CoreSpec n} {S:Finset (State n)}
    (hs:∀ x,F n x∈S↔x∈S)
    (H:∀ x∈S,x∉D.core→∀ e,changeHead x e∈S)
    (x:State n) (i:Fin (n+1)) (e:Fin 4) (hx:x∈S) (hc:x∉D.core):changeAt x i e∈S := by
  let u:=(F n^i.val) x
  let v:=(F n^i.val) (changeAt x i e)
  have hu:(F n).SameCycle x u:=SameCycle.rfl.pow_right
  have hv:(F n).SameCycle (changeAt x i e) v:=SameCycle.rfl.pow_right
  have E:v=changeHead u e:=change_rotate x i e
  have huc:u∉D.core:=fun h=>hc ((same_mem D.stable hu).2 h)
  apply (same_mem hs hv).2
  rw [E]
  exact H u ((same_mem hs hu).1 hx) huc e

end QuaternaryEditReach
#print axioms QuaternaryEditReach.reach_change
#print axioms QuaternaryEditReach.close_change
