import PackedTopoOrder
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

theorem rankCount_fin_bijection {n : ℕ} (f : Fin n→Fin n)
    (hi:Function.Injective f) (e:Fin n) :
    (Finset.univ.filter (fun x:Fin n=>(f x).val<(f e).val)).card=(f e).val := by
  rw [←Finset.card_range (f e).val]
  apply Finset.card_bij (fun a _=>(f a).val)
  · intro a ha
    simpa using ha
  · intro a ha b hb h
    exact hi (Fin.ext h)
  · intro j hj
    have hj':j<(f e).val:=Finset.mem_range.mp hj
    let j':Fin n:=⟨j,hj'.trans (f e).isLt⟩
    obtain ⟨a,ha⟩:=(Finite.injective_iff_surjective.mp hi) j'
    refine ⟨a,?_,congrArg Fin.val ha⟩
    simp [ha,j']
    exact hj'

theorem selectedLeaf_rank {n : ℕ} {P : Matrix n} {k b : ℕ} {e : Fin n}
    (f : Fin n→Fin n) (hi:Function.Injective f)
    (hp:∀ i j,rel P i j → f i<f j)
    (hs:selectsWithin (.leaf e) (rel P) k b) : (f e).val=k := by
  have h:=(hs (fun i=>(f i).val) (fun i j he=>hi (Fin.ext he)) hp).1
  change (Finset.univ.filter (fun x:Fin n=>(f x).val<(f e).val)).card=k at h
  rw [rankCount_fin_bijection f hi e] at h
  exact h

structure TwoTopoLeafCert where
  first : PackedTopo
  second : PackedTopo
  pivot : ℕ

/-- Two admissible total orders with different keys in the requested
rank rule out every zero-comparison leaf. Transitivity of the entire
relation does not need to be checked for this subclaim. -/
def twoTopoLeafCheck (n P k : ℕ) (C : TwoTopoLeafCert) : Bool :=
  if hn:0<n then
    let e:Fin n:=⟨C.pivot%n,Nat.mod_lt _ hn⟩
    packedTopoCheck n P C.first &&
    packedTopoCheck n P C.second &&
    decide ((C.first.rank hn e).val=k ∧ (C.second.rank hn e).val≠k)
  else false

theorem twoTopoLeafCheck_sound {n P k b : ℕ} {C : TwoTopoLeafCert}
    (h16:n≤16) (h:twoTopoLeafCheck n P k C=true) :
    ∀ e:Fin n, ¬ selectsWithin (.leaf e) (rel (wordMatrix n P)) k b := by
  by_cases hn:0<n
  · simp only [twoTopoLeafCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hA,hB⟩,h1,h2⟩:=h
    obtain ⟨hiA,hpA⟩:=packedTopoCheck_sound hn h16 hA
    obtain ⟨hiB,hpB⟩:=packedTopoCheck_sound hn h16 hB
    let p:Fin n:=⟨C.pivot%n,Nat.mod_lt _ hn⟩
    intro e hs
    by_cases he:e=p
    · subst e
      exact h2 (selectedLeaf_rank (C.second.rank hn) hiB hpB hs)
    · have h0:=selectedLeaf_rank (C.first.rank hn) hiA hpA hs
      exact he (hiA (Fin.ext (h0.trans h1.symm)))
  · simp [twoTopoLeafCheck,hn] at h

#print axioms twoTopoLeafCheck_sound
end SelectionProjection.Certificate.WideGeneral
