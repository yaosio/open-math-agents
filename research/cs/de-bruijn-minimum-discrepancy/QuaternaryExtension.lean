import QuaternaryGreedy
namespace QuaternaryExtension
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy BinaryJoin BinaryGreedy
set_option maxHeartbeats 0

def Free {n:Nat} (s:State n):Prop := ∀ t,(F n).SameCycle s t→∀ a,Safe t a

theorem free_same {n:Nat} {s t:State n} (h:(F n).SameCycle s t) : Free s ↔ Free t := by
  constructor
  · intro H u hu a
    exact H u (h.trans hu) a
  · intro H u hu a
    exact H u (h.symm.trans hu) a

-- If all nonfree orbits are already present, every regular boundary
-- edge can be taken: translate its source to match its current depth.
theorem regular_crossing {n:Nat} {D:CoreSpec n} {S:Finset (State n)}
    {p:Perm (State n)} {d:State n→Fin 4} (I:Inv D S p d)
    (nonfree:∀ x∉S,Free x)
    (x:State n) (hx:x∈S) (hxC:x∉D.core) (e:Fin 4)
    (hv:changeHead x e∉S) :
    ∃ a,a∈S ∧ partner d a∉S ∧ ∀ z,(F n).SameCycle (partner d a) z → Safe z (head a+1) := by
  let v:=changeHead x e
  let t:=d x-(head v+1)
  let x':=translateQ x t
  let v':=translateQ v t
  have hx':x'∈S:=(same_mem I.stable (translate_cycle x t)).1 hx
  have Hd:d x'=d x:=(same_depth I hxC (translate_cycle x t)).symm
  have Hhead:head v'+1=d x:=by
    change (v 0+t)+1=d x
    change (head v+(d x-(head v+1)))+1=d x
    abel
  have E:v'=partner d x':=by
    unfold partner
    rw [Hd]
    have J:changeHead x' e=v':=translate_comm x t e
    have He:head v'=head x'+e:=by rw [←J,head_change]
    rw [←Hhead,He]
    have C:head x'+e+1-(head x'+1)=e:=by abel
    rw [C,J]
  have Hv:v'∉S:=fun h=>hv ((same_mem I.stable (translate_cycle v t)).2 h)
  rw [E] at Hv
  exact ⟨x',hx',Hv,fun z hz=>nonfree _ Hv z hz (head x'+1)⟩

theorem finish_from_seed {n:Nat} {D:CoreSpec n} {S0:Finset (State n)}
    {p0:Perm (State n)} {d0:State n→Fin 4} (I0:Inv D S0 p0 d0)
    (nonfree:∀ x∉S0,Free x)
    (connected_regular:∀ S:Finset (State n),S0⊆S→(∀ x,F n x∈S ↔ x∈S) →
       (∀ x∈S,x∉D.core→∀ e,changeHead x e∈S) → S=Finset.univ) :
    ∃ (p:Perm (State n)) (d:State n→Fin 4),QuaternaryFinal.Inv p d := by
  classical
  let C:Finset (Finset (State n)):=Finset.univ.filter (fun S=>S0⊆S ∧ ∃ p d,Inv D S p d)
  have hC:C.Nonempty:=⟨S0,by simp [C];exact ⟨p0,d0,I0⟩⟩
  obtain ⟨S,hs,hmax⟩:=Finset.exists_max_image C Finset.card hC
  have H:S0⊆S ∧ ∃ p d,Inv D S p d:=by simpa [C] using hs
  obtain ⟨hS, p,d,I⟩:=H
  have Hclosed:∀ x∈S,x∉D.core→∀ e,changeHead x e∈S:=by
    intro x hx hxC e
    by_contra hv
    obtain ⟨a,ha,hb,hSafe⟩:=regular_crossing I (fun z hz=>nonfree z (fun hz0=>hz (hS hz0))) x hx hxC e hv
    obtain ⟨U,q,d',hsub,IU⟩:=extend I a ha hb hSafe
    have hUC:U∈C:=by simp [C];exact ⟨hS.trans hsub.1, q,d',IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hsub))
  have E:=connected_regular S hS I.stable Hclosed
  exact ⟨p,d,final_inv (E ▸ I)⟩

end QuaternaryExtension
#print axioms QuaternaryExtension.regular_crossing
#print axioms QuaternaryExtension.finish_from_seed
