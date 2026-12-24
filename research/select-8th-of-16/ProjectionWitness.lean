import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
namespace SelectionProjection

/-- Generic finite-key comparison tree, independent of the pending
16-key statement. The trace records the comparisons actually made. -/
inductive Tree (n:ℕ) where
  | leaf : Fin n → Tree n
  | cmp : Fin n → Fin n → Tree n → Tree n → Tree n

def Tree.run {n:ℕ} (v:Fin n→ℕ) : Tree n→Fin n
  | .leaf a=>a
  | .cmp i j a b=>if v i<v j then a.run v else b.run v

def Tree.trace {n:ℕ} (v:Fin n→ℕ) : Tree n→List (Fin n×Fin n)
  | .leaf _=>[]
  | .cmp i j a b=>(i,j)::(if v i<v j then a.trace v else b.trace v)

/-- Only outcomes of comparisons on the actual old path need
be preserved to preserve the output. -/
theorem run_eq_of_trace {n:ℕ} (t:Tree n) (v w:Fin n→ℕ)
    (h:∀a∈t.trace v,v a.1<v a.2↔w a.1<w a.2):t.run v=t.run w:=by
  induction t with
  | leaf a=>rfl
  | cmp i j a b ihA ihB=>
    have hfirst:=h (i,j) (by simp [Tree.trace])
    by_cases hv:v i<v j
    · have hw:=hfirst.mp hv
      simp [Tree.run,hv,hw]
      apply ihA
      intro s hs
      apply h
      simp [Tree.trace,hv,hs]
    · have hw:¬w i<w j:=fun hh=>hv (hfirst.mpr hh)
      simp [Tree.run,hv,hw]
      apply ihB
      intro s hs
      apply h
      simp [Tree.trace,hv,hs]

def raiseAbove {n:ℕ} (v:Fin n→ℕ) (x e:Fin n) (a:Fin n):ℕ:=
  if a=x then 2*v e+1 else 2*v a

theorem raise_injective {n:ℕ} {v:Fin n→ℕ} (hv:Function.Injective v) (x e:Fin n):
    Function.Injective (raiseAbove v x e):=by
  intro a b h
  unfold raiseAbove at h
  by_cases ha:a=x <;> by_cases hb:b=x <;> simp [ha,hb] at h
  · exact ha.trans hb.symm
  · omega
  · omega
  · exact hv (by omega)

/-- If x was below the returned key e, moving it just above e
removes exactly one element from the set of keys below e. -/
theorem raise_rank {n:ℕ} {v:Fin n→ℕ} {x e:Fin n}
    (hBelow:v x<v e):
    (Finset.univ.filter fun a=>raiseAbove v x e a<raiseAbove v x e e).card+1=
      (Finset.univ.filter fun a=>v a<v e).card:=by
  classical
  have hne:e≠x:=by intro h;subst e;omega
  have hSet:(Finset.univ.filter fun a=>raiseAbove v x e a<raiseAbove v x e e)=
      (Finset.univ.filter fun a=>v a<v e).erase x:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,raiseAbove,if_neg hne]
    by_cases ha:a=x
    · subst a;simp
    · simp [ha]
  rw [hSet,Finset.card_erase_of_mem (by simp [hBelow])]
  have hh:0<(Finset.univ.filter fun a=>v a<v e).card:=Finset.card_pos.mpr ⟨x,by simp [hBelow]⟩
  omega

#print axioms run_eq_of_trace
#print axioms raise_injective
#print axioms raise_rank
end SelectionProjection

namespace SelectionProjection

/-- A correct tree under initial constraints P must make a comparison
in which any lower excluded key x with no known successor outside U
loses to a key outside U. Otherwise x can be moved just above the
answer, preserving the entire path while changing the answer's rank.
This is the local mandatory-comparison lemma for the projection bound. -/
theorem forced_lower_comparison {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ) (x:Fin n) (U:Finset (Fin n))
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:v x<v (t.run v))
    (hUp:∀y∈U,v (t.run v)<v y) (hNo:∀y,P x y→y∈U):
    ∃y:Fin n,y∉U∧v x<v y∧((x,y)∈t.trace v∨(y,x)∈t.trace v):=by
  classical
  let e:=t.run v
  let w:=raiseAbove v x e
  have hU:∀y∈U,v e<v y:=hUp
  by_contra! hBad
  have hPath:∀a∈t.trace v,v a.1<v a.2↔w a.1<w a.2:=by
    rintro ⟨i,j⟩ hij
    change v i<v j↔w i<w j
    by_cases hi:i=x
    · subst i
      by_cases hj:j=x
      · subst j;simp
      · by_cases h:v x<v j
        · have hju:j∈U:=by
            by_contra! hnot
            exact (hBad j hnot h).1 hij
          have hh:=hU j hju
          simp [w,raiseAbove,hj,h]
          change 2*v e+1<2*v j
          omega
        · have hh:v j≤v x:=by omega
          simp [w,raiseAbove,hj,h]
          change 2*v j≤2*v e+1
          change v x<v e at hBelow
          omega
    · by_cases hj:j=x
      · subst j
        by_cases h:v x<v i
        · have hiu:i∈U:=by
            by_contra! hnot
            exact (hBad i hnot h).2 hij
          have hh:=hU i hiu
          have hn:¬v i<v x:=by omega
          simp [w,raiseAbove,hi,hn]
          change 2*v e+1≤2*v i
          omega
        · have hlt:v i<v x:=by
            have hneq:v i≠v x:=fun h=>hi (hv h)
            omega
          simp [w,raiseAbove,hi,hlt]
          change 2*v i<2*v e+1
          change v x<v e at hBelow
          omega
      · simp [w,raiseAbove,hi,hj]
  have hP':∀i j,P i j→w i<w j:=by
    intro i j h
    have hvij:=hP i j h
    by_cases hi:i=x
    · subst i
      have hj:j≠x:=by intro hh;subst j;omega
      have hh:=hU j (hNo j h)
      simp [w,raiseAbove,hj]
      change 2*v e+1<2*v j
      omega
    · by_cases hj:j=x
      · subst j
        simp [w,raiseAbove,hi]
        change 2*v i<2*v e+1
        change v x<v e at hBelow
        omega
      · simp [w,raiseAbove,hi,hj,hvij]
  have hRun:t.run v=t.run w:=run_eq_of_trace t v w hPath
  have old:=hCorrect v hv hP
  have new:=hCorrect w (raise_injective hv x e) hP'
  have rank:=raise_rank (x:=x) (e:=e) hBelow
  change (Finset.univ.filter fun a=>v a<v e).card=k at old
  change (Finset.univ.filter fun a=>w a<w (t.run w)).card=k at new
  rw [←hRun] at new
  change (Finset.univ.filter fun a=>raiseAbove v x e a<raiseAbove v x e e).card=k at new
  omega

#print axioms forced_lower_comparison
end SelectionProjection

namespace SelectionProjection

def lowerBelow {n:ℕ} (v:Fin n→ℕ) (x e:Fin n) (a:Fin n):ℕ:=
  if a=x then 2*v e+1 else 2*v a+2

theorem lower_injective {n:ℕ} {v:Fin n→ℕ} (hv:Function.Injective v) (x e:Fin n):
    Function.Injective (lowerBelow v x e):=by
  intro a b h
  unfold lowerBelow at h
  by_cases ha:a=x <;> by_cases hb:b=x <;> simp [ha,hb] at h
  · exact ha.trans hb.symm
  · omega
  · omega
  · exact hv (by omega)

theorem lower_rank {n:ℕ} {v:Fin n→ℕ} {x e:Fin n}
    (hAbove:v e<v x):
    (Finset.univ.filter fun a=>lowerBelow v x e a<lowerBelow v x e e).card=
      (Finset.univ.filter fun a=>v a<v e).card+1:=by
  classical
  have hne:e≠x:=by intro h;subst e;omega
  have hSet:(Finset.univ.filter fun a=>lowerBelow v x e a<lowerBelow v x e e)=
      insert x (Finset.univ.filter fun a=>v a<v e):=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,lowerBelow,if_neg hne]
    by_cases ha:a=x
    · subst a;simp
    · simp [ha]
  rw [hSet,Finset.card_insert_of_notMem (by simp [show ¬v x<v e by omega])]

/-- Dually every excluded upper key with no known predecessor
outside D must receive a comparison from outside D. Otherwise
move it immediately below the output, preserving the path. -/
theorem forced_upper_comparison {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ) (x:Fin n) (D:Finset (Fin n))
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hAbove:v (t.run v)<v x)
    (hDown:∀y∈D,v y<v (t.run v)) (hNo:∀y,P y x→y∈D):
    ∃y:Fin n,y∉D∧v y<v x∧((x,y)∈t.trace v∨(y,x)∈t.trace v):=by
  classical
  let e:=t.run v
  let w:=lowerBelow v x e
  have hD:∀y∈D,v y<v e:=hDown
  change v e<v x at hAbove
  by_contra! hBad
  have hPath:∀a∈t.trace v,v a.1<v a.2↔w a.1<w a.2:=by
    rintro ⟨i,j⟩ hij
    change v i<v j↔w i<w j
    by_cases hi:i=x
    · subst i
      by_cases hj:j=x
      · subst j;simp
      · by_cases h:v j<v x
        · have hjd:j∈D:=by
            by_contra! hnot
            exact (hBad j hnot h).1 hij
          have hh:=hD j hjd
          have hn:¬v x<v j:=by omega
          simp [w,lowerBelow,hj,hn]
          omega
        · have hlt:v x<v j:=by
            have hneq:v j≠v x:=fun h=>hj (hv h)
            omega
          simp [w,lowerBelow,hj,hlt]
          omega
    · by_cases hj:j=x
      · subst j
        by_cases h:v i<v x
        · have hid:i∈D:=by
            by_contra! hnot
            exact (hBad i hnot h).2 hij
          have hh:=hD i hid
          simp [w,lowerBelow,hi,h]
          omega
        · have hh:v x<v i:=by
            have hneq:v i≠v x:=fun h=>hi (hv h)
            omega
          simp [w,lowerBelow,hi,h]
          omega
      · simp [w,lowerBelow,hi,hj]
  have hP':∀i j,P i j→w i<w j:=by
    intro i j h
    have hvij:=hP i j h
    by_cases hi:i=x
    · subst i
      have hj:j≠x:=by intro hh;subst j;omega
      simp [w,lowerBelow,hj]
      omega
    · by_cases hj:j=x
      · subst j
        have hh:=hD i (hNo i h)
        simp [w,lowerBelow,hi]
        omega
      · simp [w,lowerBelow,hi,hj,hvij]
  have hRun:t.run v=t.run w:=run_eq_of_trace t v w hPath
  have old:=hCorrect v hv hP
  have new:=hCorrect w (lower_injective hv x e) hP'
  have rank:=lower_rank (x:=x) (e:=e) hAbove
  change (Finset.univ.filter fun a=>v a<v e).card=k at old
  change (Finset.univ.filter fun a=>w a<w (t.run w)).card=k at new
  rw [←hRun] at new
  change (Finset.univ.filter fun a=>lowerBelow v x e a<lowerBelow v x e e).card=k at new
  omega

#print axioms forced_upper_comparison
end SelectionProjection

namespace SelectionProjection

def Tree.orientedTrace {n:ℕ} (v:Fin n→ℕ) (t:Tree n):List (Fin n×Fin n):=
  (t.trace v).map fun a=>if v a.1<v a.2 then a else (a.2,a.1)

theorem oriented_mem {n:ℕ} (t:Tree n) (v:Fin n→ℕ) {x y:Fin n}
    (h:v x<v y) (hm:(x,y)∈t.trace v∨(y,x)∈t.trace v):
    (x,y)∈t.orientedTrace v:=by
  unfold Tree.orientedTrace
  rcases hm with hm|hm
  · exact List.mem_map.mpr ⟨(x,y),hm,by simp [h]⟩
  · have hn:¬v y<v x:=by omega
    exact List.mem_map.mpr ⟨(y,x),hm,by simp [hn]⟩

/-- Every mandatory deleted lower/upper key requires a distinct
skipped comparison. The lower witnesses have their smaller
endpoint in D and larger endpoint outside U; the upper witnesses
have larger endpoint in U and smaller outside D. Thus no charged
comparison is shared, even when there are cycles in the query
history or repeated comparisons. -/
theorem skipped_comparison_count {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→y∈U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈D):
    X.card+Y.card≤((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).length:=by
  classical
  have hL (x:X):∃y:Fin n,y∉U∧v x<v y∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=
    forced_lower_comparison t P v hv k x.val U hP hCorrect (hBelow _ (hXD x.property)) hAbove (hNoLower _ x.property)
  have hR (x:Y):∃y:Fin n,y∉D∧v y<v x∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=
    forced_upper_comparison t P v hv k x.val D hP hCorrect (hAbove _ (hYU x.property)) hBelow (hNoUpper _ x.property)
  let f (x:X):Fin n×Fin n:=(x.val,Classical.choose (hL x))
  let g (x:Y):Fin n×Fin n:=(Classical.choose (hR x),x.val)
  let A:=X.attach.image f
  let B:=Y.attach.image g
  have hf:Function.Injective f:=by
    intro a b h
    exact Subtype.ext (congrArg Prod.fst h)
  have hg:Function.Injective g:=by
    intro a b h
    exact Subtype.ext (congrArg Prod.snd h)
  have hCardA:A.card=X.card:=by unfold A;rw [Finset.card_image_of_injective _ hf,Finset.card_attach]
  have hCardB:B.card=Y.card:=by unfold B;rw [Finset.card_image_of_injective _ hg,Finset.card_attach]
  have hDis:Disjoint A B:=Finset.disjoint_left.mpr (by
    intro s hsA hsB
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hsA
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hsB
    have hEq:(f a).2=(g b).2:=congrArg Prod.snd (ha.trans hb.symm)
    have hN:Classical.choose (hL a)∉U:=(Classical.choose_spec (hL a)).1
    exact hN (by change Classical.choose (hL a)=b.val at hEq;rw [hEq];exact hYU b.property))
  let S:=((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).toFinset
  have hSub:A∪B⊆S:=by
    intro s hs
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hs
      have h:=Classical.choose_spec (hL a)
      unfold S
      rw [List.mem_toFinset,List.mem_filter]
      refine ⟨oriented_mem t v h.2.1 h.2.2,?_⟩
      simp [f,hXD a.property]
    · obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hs
      have h:=Classical.choose_spec (hR b)
      unfold S
      rw [List.mem_toFinset,List.mem_filter]
      refine ⟨oriented_mem t v h.2.1 (h.2.2.symm),?_⟩
      simp [g,hYU b.property]
  have hle: (A∪B).card≤S.card:=Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDis,hCardA,hCardB] at hle
  exact hle.trans (List.toFinset_card_le _)

#print axioms skipped_comparison_count
end SelectionProjection

namespace SelectionProjection

/-- Projection removes all comparisons involving deleted keys.
The predetermined outcome is independent of the retained inputs
when the latter are sandwiched between two fixed total orders. -/
def Tree.project {n m:ℕ} (keep:Fin n→Option (Fin m)) (fallback:Fin m)
    (fixed:Fin n→Fin n→Bool) : Tree n→Tree m
  | .leaf a=>.leaf ((keep a).getD fallback)
  | .cmp i j a b=>
    match keep i,keep j with
    | some i',some j'=>.cmp i' j' (a.project keep fallback fixed) (b.project keep fallback fixed)
    | _,_=>if fixed i j then a.project keep fallback fixed else b.project keep fallback fixed

/-- For an input extension matching fixed deleted-key outcomes and
retained-key order, the projected tree has the corresponding output,
and performs exactly the old comparisons whose endpoints were both
retained. This is a path-level statement and hence uses actual cost,
not syntactic depth of unreachable branches. -/
theorem project_run_cost {n m:ℕ} (t:Tree n) (keep:Fin n→Option (Fin m))
    (fallback:Fin m) (fixed:Fin n→Fin n→Bool) (v:Fin n→ℕ) (w:Fin m→ℕ)
    (hKeep:∀i j i' j',keep i=some i'→keep j=some j'→(v i<v j↔w i'<w j'))
    (hFixed:∀i j,(keep i=none∨keep j=none)→(v i<v j↔fixed i j=true)):
    (t.project keep fallback fixed).run w=(keep (t.run v)).getD fallback ∧
      ((t.project keep fallback fixed).trace w).length=
        ((t.trace v).filter fun a=>(keep a.1).isSome&&(keep a.2).isSome).length:=by
  induction t with
  | leaf a=>simp [Tree.project,Tree.run,Tree.trace]
  | cmp i j a b ihA ihB=>
    cases hi:keep i <;> cases hj:keep j
    · have hB:=hFixed i j (Or.inl hi)
      by_cases hv:v i<v j
      · have hF:=hB.mp hv
        simpa [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hF] using ihA
      · have hF:fixed i j=false:=Bool.eq_false_iff.mpr (fun h=>hv (hB.mpr h))
        simpa [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hF] using ihB
    · have hB:=hFixed i j (Or.inl hi)
      by_cases hv:v i<v j
      · have hF:=hB.mp hv
        simpa [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hF] using ihA
      · have hF:fixed i j=false:=Bool.eq_false_iff.mpr (fun h=>hv (hB.mpr h))
        simpa [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hF] using ihB
    · have hB:=hFixed i j (Or.inr hj)
      by_cases hv:v i<v j
      · have hF:=hB.mp hv
        simpa [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hF] using ihA
      · have hF:fixed i j=false:=Bool.eq_false_iff.mpr (fun h=>hv (hB.mpr h))
        simpa [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hF] using ihB
    · rename_i i' j'
      have hB:=hKeep i j i' j' hi hj
      by_cases hv:v i<v j
      · have hw:=hB.mp hv
        simp [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hw,ihA.1,ihA.2]
      · have hw:¬w i'<w j':=fun h=>hv (hB.mpr h)
        simp [Tree.project,Tree.run,Tree.trace,hi,hj,hv,hw,ihB.1,ihB.2]

#print axioms project_run_cost
end SelectionProjection

namespace SelectionProjection

theorem filter_complement_length {α:Type} (l:List α) (f:α→Bool):
    (l.filter f).length+(l.filter fun x=> !(f x)).length=l.length:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    cases h:f a <;> simp [h,ih] <;> omega

theorem filtered_map_bound {α β:Type} (l:List α) (f:α→β) (g:β→Bool) (h:α→Bool)
    (hImp:∀a,g (f a)=true→h a=true):
    ((l.map f).filter g).length≤(l.filter h).length:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    by_cases hg:g (f a)=true
    · have hh:=hImp a hg
      simp [hg,hh,ih]
    · have hn:g (f a)=false:=Bool.eq_false_iff.mpr hg
      cases hh:h a <;> simp [hn,hh] <;> omega

/-- Pathwise projection lower bound: the smaller projected tree
saves at least the number of mandatory deleted lower/upper keys
on EVERY input extension, not just a single worst-case input.
Combined with the rank-preserving extension of inputs, this
transfers any lower bound of the projected problem. -/
theorem projection_path_savings {n m:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→y∈U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈D)
    (keep:Fin n→Option (Fin m)) (fallback:Fin m) (fixed:Fin n→Fin n→Bool) (w:Fin m→ℕ)
    (hDelete:∀i,i∈D∨i∈U→keep i=none)
    (hKeep:∀i j i' j',keep i=some i'→keep j=some j'→(v i<v j↔w i'<w j'))
    (hFixed:∀i j,(keep i=none∨keep j=none)→(v i<v j↔fixed i j=true)):
    ((t.project keep fallback fixed).trace w).length+X.card+Y.card≤(t.trace v).length:=by
  classical
  let f:Fin n×Fin n→Bool:=fun a=>(keep a.1).isSome&&(keep a.2).isSome
  have hCount:=skipped_comparison_count t P v hv k D U X Y hXD hYU hP hCorrect hBelow hAbove hNoLower hNoUpper
  have hBound:((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).length≤
      ((t.trace v).filter fun a=> !(f a)).length:=by
    unfold Tree.orientedTrace
    apply filtered_map_bound
    rintro ⟨i,j⟩ h
    by_cases hlt:v i<v j
    · simp [hlt] at h
      rcases h with hi|hj
      · simp [f,hDelete i (Or.inl hi)]
      · simp [f,hDelete j (Or.inr hj)]
    · simp [hlt] at h
      rcases h with hj|hi
      · simp [f,hDelete j (Or.inl hj)]
      · simp [f,hDelete i (Or.inr hi)]
  have hPart:=filter_complement_length (t.trace v) f
  have hProj:((t.project keep fallback fixed).trace w).length=((t.trace v).filter f).length:=
    (project_run_cost t keep fallback fixed v w hKeep hFixed).2
  omega

#print axioms projection_path_savings
end SelectionProjection

namespace SelectionProjection

def selectsWithin {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop) (k b:ℕ):Prop:=
  ∀v:Fin n→ℕ,Function.Injective v→(∀i j,P i j→v i<v j)→
    (Finset.univ.filter fun a=>v a<v (t.run v)).card=k∧(t.trace v).length≤b

/-- The full projection-transfer principle separated from the
order-embedding construction. For every reduced input, a fixed
lower/middle/upper concatenation supplies the stated extension
conditions. Given these, a projected tree selects the reduced
rank with worst-case cost b-|X|-|Y|. -/
theorem transfer_of_extensions {n m:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop)
    (k k' b:ℕ) (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hNoLower:∀x∈X,∀y,P x y→y∈U) (hNoUpper:∀x∈Y,∀y,P y x→y∈D)
    (keep:Fin n→Option (Fin m)) (fallback:Fin m) (fixed:Fin n→Fin n→Bool)
    (hDelete:∀i,i∈D∨i∈U→keep i=none)
    (hT:selectsWithin t P k b)
    (hExtend:∀w:Fin m→ℕ,Function.Injective w→(∀i j,Q i j→w i<w j)→
      ∃v:Fin n→ℕ,Function.Injective v∧(∀i j,P i j→v i<v j)∧
        (∀i j i' j',keep i=some i'→keep j=some j'→(v i<v j↔w i'<w j'))∧
        (∀i j,(keep i=none∨keep j=none)→(v i<v j↔fixed i j=true))∧
        (∀e:Fin n,(Finset.univ.filter fun a=>v a<v e).card=k→
          (∀x∈D,v x<v e)∧(∀y∈U,v e<v y)∧
          ∃e':Fin m,keep e=some e'∧(Finset.univ.filter fun a=>w a<w e').card=k')):
    selectsWithin (t.project keep fallback fixed) Q k' (b-(X.card+Y.card)):=by
  intro w hw hQ
  obtain ⟨v,hv,hP,hKeep,hFixed,hRank⟩:=hExtend w hw hQ
  obtain ⟨hOld,hBudget⟩:=hT v hv hP
  obtain ⟨hBelow,hAbove,e',he',hRank'⟩:=hRank (t.run v) hOld
  have hRun: (t.project keep fallback fixed).run w=e':=by
    rw [(project_run_cost t keep fallback fixed v w hKeep hFixed).1,he']
    rfl
  have hSave:=projection_path_savings t P v hv k D U X Y hXD hYU hP
    (fun u hu h=> (hT u hu h).1) hBelow hAbove hNoLower hNoUpper keep fallback fixed w hDelete hKeep hFixed
  exact ⟨by rwa [hRun],by omega⟩

#print axioms transfer_of_extensions
end SelectionProjection
