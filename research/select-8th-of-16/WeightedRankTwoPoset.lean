import WeightedRankTwo
import ProjectionWitness
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Find
open scoped BigOperators
namespace WeightedRankTwo

/-- The order relation is oriented from smaller to larger. -/
def pred {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (i:Fin n):Finset (Fin n):=
  Finset.univ.filter fun j=>P j i

def rootSet {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]:Finset (Fin n):=
  Finset.univ.filter fun i=>pred P i=∅

def childSet {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (r:Fin n):Finset (Fin n):=
  Finset.univ.filter fun i=>pred P i={r}

def posetBank {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (c:Fin n→ℕ):Bank (Fin n):=
  ⟨rootSet P,fun r=>(childSet P r).card,c⟩

theorem pred_mem {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (i j:Fin n):
    j∈pred P i↔P j i:=by simp [pred]
theorem root_mem {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (i:Fin n):
    i∈rootSet P↔pred P i=∅:=by simp [rootSet]
theorem child_mem {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (r i:Fin n):
    i∈childSet P r↔pred P i={r}:=by simp [childSet]

def added {n:ℕ} (P:Fin n→Fin n→Prop) (x y:Fin n) (a b:Fin n):Prop:=
  P a b∨((a=x∨P a x)∧(b=y∨P y b))

instance {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (x y:Fin n):
    DecidableRel (added P x y):=fun a b=>inferInstanceAs (Decidable (P a b∨((a=x∨P a x)∧(b=y∨P y b))))

theorem added_trans {n:ℕ} (P:Fin n→Fin n→Prop)
    (hTrans:∀a b c,P a b→P b c→P a c) (x y:Fin n)
    (hne:x≠y) (hxy:¬P y x):
    ∀a b c,added P x y a b→added P x y b c→added P x y a c:=by
  intro a b c h1 h2
  rcases h1 with h1|⟨hax,hyb⟩ <;> rcases h2 with h2|⟨hbx,hyc⟩
  · exact Or.inl (hTrans _ _ _ h1 h2)
  · refine Or.inr ⟨?_,hyc⟩
    rcases hbx with rfl|hbx
    · exact Or.inr h1
    · exact Or.inr (hTrans _ _ _ h1 hbx)
  · refine Or.inr ⟨hax,?_⟩
    rcases hyb with rfl|hyb
    · exact Or.inr h2
    · exact Or.inr (hTrans _ _ _ hyb h2)
  · exfalso
    rcases hyb with rfl|hyb <;> rcases hbx with rfl|hbx
    · exact hne rfl
    · exact hxy hbx
    · exact hxy hyb
    · exact hxy (hTrans _ _ _ hyb hbx)

theorem added_irrefl {n:ℕ} (P:Fin n→Fin n→Prop)
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (x y:Fin n) (hne:x≠y) (hxy:¬P y x):∀a,¬added P x y a a:=by
  intro a h
  rcases h with h|⟨hax,hya⟩
  · exact hIrrefl _ h
  · rcases hax with rfl|hax <;> rcases hya with rfl|hya
    · exact hne rfl
    · exact hxy hya
    · exact hxy hax
    · exact hxy (hTrans _ _ _ hya hax)

theorem added_pred {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y j:Fin n):
    pred (added P x y) j =
      pred P j ∪ (if j=y∨P y j then insert x (pred P x) else ∅) := by
  ext a
  simp only [Finset.mem_union,pred_mem,added]
  by_cases h:j=y∨P y j
  · simp [h,pred_mem]
  · simp [h]

theorem pred_subset_added {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y j:Fin n):pred P j⊆pred (added P x y) j:=by
  rw [added_pred];exact Finset.subset_union_left

theorem roots_duel {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y:Fin n) (hx:pred P x=∅) (_hy:pred P y=∅):
    rootSet (added P x y)=(rootSet P).erase y:=by
  ext j
  rw [root_mem,Finset.mem_erase,root_mem,added_pred,hx]
  by_cases h:j=y∨P y j
  · simp [h]
    intro hne hEmpty
    rcases h with he|hP
    · exact hne he
    · have hm: y∈pred P j:=(pred_mem P j y).mpr hP
      rw [hEmpty] at hm
      simp at hm
  · have hh:=not_or.mp h
    simp [hh.1,hh.2]

theorem roots_nonroot {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y:Fin n) (hy:pred P y≠∅):
    rootSet (added P x y)=rootSet P:=by
  ext j
  rw [root_mem,root_mem,added_pred]
  by_cases h:j=y∨P y j
  · have hj:pred P j≠∅:=by
      rcases h with rfl|hP
      · exact hy
      · intro he
        have hm: y∈pred P j:=(pred_mem P j y).mpr hP
        rw [he] at hm;simp at hm
    simp [h,hj]
  · simp [h]

theorem not_singleton_of_two {α:Type} [DecidableEq α] {S:Finset α}
    {a b r:α} (ha:a∈S) (hb:b∈S) (hab:a≠b):S≠{r}:=by
  intro h
  rw [h,Finset.mem_singleton] at ha hb
  exact hab (ha.trans hb.symm)

theorem childSet_duel {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y r:Fin n) (hx:pred P x=∅) (hy:pred P y=∅)
    (hxy:x≠y) (hry:r≠y):
    childSet (added P x y) r =
      if r=x then insert y (childSet P r) else childSet P r:=by
  ext j
  rw [child_mem,added_pred,hx]
  have hyNot:y∉childSet P r:=by
    rw [child_mem,hy];simp
  by_cases hj:j=y
  · subst j
    by_cases hrx:r=x
    · simp [hrx,hy]
    · simp [hy,hrx,hyNot,Ne.symm hrx]
  · by_cases hyj:P y j
    · have hp:y∈pred P j:=(pred_mem P j y).mpr hyj
      have hOld:pred P j≠{r}:=by
        intro e;rw [e,Finset.mem_singleton] at hp;exact hry hp.symm
      have hNew:pred P j∪{x}≠{r}:=
        not_singleton_of_two (Finset.mem_union_left _ hp)
          (Finset.mem_union_right _ (Finset.mem_singleton_self x)) hxy.symm
      have hNew':insert x (pred P j)≠{r}:=by simpa [Finset.union_singleton] using hNew
      by_cases hrx:r=x
      · subst r; simp [hj,hyj,child_mem,hOld,hNew']
      · simp [hrx,hj,hyj,child_mem,hOld,hNew']
    · by_cases hrx:r=x <;> simp [hj,hyj,hrx,child_mem]

theorem childSet_nonroot {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (x y r:Fin n) (hy:pred P y≠∅):
    (childSet P r).erase y⊆childSet (added P x y) r:=by
  intro j hj
  obtain ⟨hne,hc⟩:=Finset.mem_erase.mp hj
  have hOld:pred P j={r}:=(child_mem P r j).mp hc
  have hY:¬P y j:=by
    intro hP
    obtain ⟨z,hz⟩:=Finset.nonempty_iff_ne_empty.mpr hy
    have hzy:P z y:=(pred_mem P y z).mp hz
    have hne':z≠y:=by intro h;subst z;exact hIrrefl y hzy
    have hyJ:y∈pred P j:=(pred_mem P j y).mpr hP
    have hzJ:z∈pred P j:=(pred_mem P j z).mpr (hTrans _ _ _ hzy hP)
    exact not_singleton_of_two hzJ hyJ hne' hOld
  rw [child_mem,added_pred]
  simp [hne,hY,hOld]

theorem childCard_nonroot {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (x y r:Fin n) (hy:pred P y≠∅):
    (childSet P r).card≤(childSet (added P x y) r).card+1:=by
  have h:=Finset.card_le_card (childSet_nonroot P hTrans hIrrefl x y r hy)
  by_cases hm:y∈childSet P r
  · rw [Finset.card_erase_of_mem hm] at h
    have hp:0<(childSet P r).card:=Finset.card_pos.mpr ⟨y,hm⟩
    omega
  · rw [Finset.erase_eq_of_notMem hm] at h
    omega

theorem measure_nonroot {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (x y:Fin n) (c:Fin n→ℕ) (hy:pred P y≠∅):
    measure (posetBank P c)≤2*measure (posetBank (added P x y) c):=by
  have hR:=roots_nonroot P x y hy
  have hterm:∀r:Fin n,term (posetBank P c) r≤2*term (posetBank (added P x y) c) r:=by
    intro r
    change 2^((childSet P r).card+c r)≤2*2^((childSet (added P x y) r).card+c r)
    rw [mul_comm 2 _,←pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have hc:=childCard_nonroot P hTrans hIrrefl x y r hy
    omega
  unfold measure pot
  change 2^(rootSet P).card*(∑ r∈rootSet P,term (posetBank P c) r)≤
    2*(2^(rootSet (added P x y)).card*(∑ r∈rootSet (added P x y),term (posetBank (added P x y) c) r))
  rw [hR]
  have hsum:=Finset.sum_le_sum (s:=rootSet P) (fun r _=>hterm r)
  rw [←Finset.mul_sum] at hsum
  calc
    _≤2^(rootSet P).card*(2*∑ r∈rootSet P,term (posetBank (added P x y) c) r):=Nat.mul_le_mul_left _ hsum
    _=_:=by ac_rfl

theorem measure_duel {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y:Fin n) (c:Fin n→ℕ) (hx:pred P x=∅) (hy:pred P y=∅)
    (hne:x≠y) (hle:term (posetBank P c) y≤term (posetBank P c) x):
    measure (posetBank P c)≤2*measure (posetBank (added P x y) c):=by
  let B:=posetBank P c
  have h1:=duel_measure B x y ((root_mem P x).mpr hx) ((root_mem P y).mpr hy) hne hle
  have hR:(duel B x y).roots=(posetBank (added P x y) c).roots:= (roots_duel P x y hx hy).symm
  have hterm:∀r∈(duel B x y).roots,term (duel B x y) r=term (posetBank (added P x y) c) r:=by
    intro r hr
    have hry:r≠y:=(Finset.mem_erase.mp hr).1
    have hC:=childSet_duel P x y r hx hy hne hry
    change 2^((Function.update (fun a=>(childSet P a).card) x ((childSet P x).card+1) r)+c r)=
      2^((childSet (added P x y) r).card+c r)
    rw [hC]
    by_cases hrx:r=x
    · subst r
      have hnot:y∉childSet P x:=by rw [child_mem,hy];simp
      simp [Finset.card_insert_of_notMem hnot]
    · simp [hrx]
  have hM:measure (duel B x y)=measure (posetBank (added P x y) c):=by
    unfold measure pot
    rw [←hR]
    congr 1
    exact Finset.sum_congr rfl hterm
  rwa [hM] at h1

#print axioms measure_nonroot
#print axioms measure_duel
end WeightedRankTwo

namespace WeightedRankTwo
open SelectionProjection

/-- Sorting by predecessor cardinalities, breaking ties by index,
gives an explicit injective natural-valued linear extension. -/
def valuation {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P] (i:Fin n):ℕ:=
  n*(pred P i).card+i.val

theorem valuation_inj {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]:
    Function.Injective (valuation P):=by
  intro a b h
  apply Fin.ext
  have hmod:=congrArg (fun z:ℕ=>z%n) h
  simpa [valuation,Nat.mul_add_mod,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hmod

theorem valuation_respects {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a):
    ∀i j,P i j→valuation P i<valuation P j:=by
  intro i j hij
  have hSub:insert i (pred P i)⊆pred P j:=by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact (pred_mem P j a).mpr hij
    · exact (pred_mem P j a).mpr (hTrans _ _ _ ((pred_mem P i a).mp ha) hij)
  have hCard:=Finset.card_le_card hSub
  have hNot:i∉pred P i:=fun hm=>hIrrefl i ((pred_mem P i i).mp hm)
  rw [Finset.card_insert_of_notMem hNot] at hCard
  unfold valuation
  calc
    n*(pred P i).card+i.val < n*(pred P i).card+n:=Nat.add_lt_add_left i.isLt _
    _=n*((pred P i).card+1):=by simp [Nat.mul_add]
    _≤n*(pred P j).card:=Nat.mul_le_mul_left n hCard
    _≤n*(pred P j).card+j.val:=Nat.le_add_right _ _

def rankOneCorrect {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop):Prop:=
  ∀v:Fin n→ℕ,Function.Injective v→(∀i j,P i j→v i<v j)→
    (Finset.univ.filter fun a=>v a<v (t.run v)).card=1

theorem terminal_roots {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (e:Fin n) (hT:rankOneCorrect (.leaf e) P):
    ∃r:Fin n,rootSet P={r}∧(childSet P r).card=1∧
      (∀j,j≠r→valuation P r<valuation P j):=by
  classical
  let v:=valuation P
  have hv:Function.Injective v:=valuation_inj P
  have hP:∀i j,P i j→v i<v j:=valuation_respects P hTrans hIrrefl
  have hRank:=hT v hv hP
  change (Finset.univ.filter fun a=>v a<v e).card=1 at hRank
  obtain ⟨r,hr⟩:=Finset.card_eq_one.mp hRank
  have hBelow:∀j:Fin n,v j<v e↔j=r:=by
    intro j
    rw [←Finset.mem_singleton,←hr]
    simp
  have hr_lt:v r<v e:=(hBelow r).mpr rfl
  have hmin:∀j,j≠r→v r<v j:=by
    intro j hne
    have hh:¬v j<v e:=fun h=>hne ((hBelow j).mp h)
    omega
  have hRE:P r e:=by
    by_contra hn
    let U:=Finset.univ.filter fun y=>v e<v y
    have hUp:∀y∈U,v e<v y:=by simp [U]
    have hNo:∀y,P r y→y∈U:=by
      intro y hy
      have hlt:=hP r y hy
      have hneq:y≠e:=fun h=>hn (h ▸ hy)
      have hneqr:y≠r:=by intro h;subst y;omega
      have hE:¬v y<v e:=fun h=>hneqr ((hBelow y).mp h)
      have hEq:v y≠v e:=fun h=>hneq (hv h)
      simp [U,show v e<v y by omega]
    obtain ⟨y,_,_,hTrace⟩:=forced_lower_comparison (.leaf e) P v hv 1 r U hP hT hr_lt hUp hNo
    simp [Tree.trace] at hTrace
  have hEY:∀y,v e<v y→P e y:=by
    intro y hy
    by_contra hn
    let good:=fun m:ℕ=>∃z:Fin n,v e<v z∧¬P e z∧v z=m
    have hex:∃m,good m:=⟨v y,y,hy,hn,rfl⟩
    obtain ⟨z,hzlt,hzNot,hzval⟩:=Nat.find_spec hex
    let D:=Finset.univ.filter fun x=>v x<v e
    have hDown:∀x∈D,v x<v e:=by simp [D]
    have hNo:∀x,P x z→x∈D:=by
      intro x hx
      have hxz:=hP x z hx
      have hne:x≠e:=fun h=>hzNot (h ▸ hx)
      have hNeV:v x≠v e:=fun h=>hne (hv h)
      by_cases hlow:v x<v e
      · simp [D,hlow]
      · have hexlt:v e<v x:=by omega
        have hbad:¬P e x:=fun hp=>hzNot (hTrans _ _ _ hp hx)
        have hle:=Nat.find_min' hex (show good (v x) from ⟨x,hexlt,hbad,rfl⟩)
        omega
    obtain ⟨x,_,_,hTrace⟩:=forced_upper_comparison (.leaf e) P v hv 1 z D hP hT hzlt hDown hNo
    simp [Tree.trace] at hTrace
  have hPredR:pred P r=∅:=by
    ext j
    simp only [pred_mem,Finset.notMem_empty,iff_false]
    intro hj
    have hlt:=hP j r hj
    have hne:j≠r:=by intro h;subst j;omega
    have hh:=hmin j hne
    omega
  have hPredE:pred P e={r}:=by
    ext j;rw [pred_mem,Finset.mem_singleton]
    constructor
    · intro h;exact (hBelow j).mp (hP _ _ h)
    · intro h;subst j;exact hRE
  have hRoots:rootSet P={r}:=by
    ext j;rw [root_mem,Finset.mem_singleton]
    constructor
    · intro hh
      by_contra hn
      by_cases hje:j=e
      · subst j;rw [hPredE] at hh;simp at hh
      · have hNeV:v j≠v e:=fun he=>hje (hv he)
        have hNot:¬v j<v e:=fun h=>hn ((hBelow j).mp h)
        have hAbove:v e<v j:=by omega
        have hm:e∈pred P j:=(pred_mem P j e).mpr (hEY j hAbove)
        rw [hh] at hm;simp at hm
    · intro h;subst j;exact hPredR
  have hChildren:childSet P r={e}:=by
    ext j;rw [child_mem,Finset.mem_singleton]
    constructor
    · intro hh
      by_contra hn
      by_cases hjr:j=r
      · subst j;rw [hPredR] at hh;simp at hh
      · have hNeV:v j≠v e:=fun he=>hn (hv he)
        have hNot:¬v j<v e:=fun h=>hjr ((hBelow j).mp h)
        have hAbove:v e<v j:=by omega
        have hm:e∈pred P j:=(pred_mem P j e).mpr (hEY j hAbove)
        rw [hh,Finset.mem_singleton] at hm
        subst e;omega
    · intro h;subst j;exact hPredE
  exact ⟨r,hRoots,by simp [hChildren],hmin⟩

#print axioms terminal_roots
end WeightedRankTwo

namespace WeightedRankTwo
open SelectionProjection

def ExhibitsWeight {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop) [DecidableRel P]
    (c:Fin n→ℕ):Prop:=
  ∃v:Fin n→ℕ,Function.Injective v∧(∀i j,P i j→v i<v j)∧
    ∃r:Fin n,(∀j,j≠r→v r<v j)∧
      measure (posetBank P c)≤2^((t.trace v).length+c r+2)

theorem exhibits_left {n:ℕ} (a b:Tree n) (x y:Fin n)
    (P Q:Fin n→Fin n→Prop) [DecidableRel P] [DecidableRel Q]
    (c:Fin n→ℕ) (hExt:∀i j,P i j→Q i j)
    (hXY:∀v:Fin n→ℕ,(∀i j,Q i j→v i<v j)→v x<v y)
    (hM:measure (posetBank P c)≤2*measure (posetBank Q c))
    (h:ExhibitsWeight a Q c):ExhibitsWeight (.cmp x y a b) P c:=by
  obtain ⟨v,hv,hQ,r,hr,hb⟩:=h
  refine ⟨v,hv,fun i j hij=>hQ _ _ (hExt _ _ hij),r,hr,?_⟩
  have hxy:=hXY v hQ
  simp only [Tree.trace,hxy,if_true,List.length_cons]
  calc
    _≤2*measure (posetBank Q c):=hM
    _≤2*2^((a.trace v).length+c r+2):=Nat.mul_le_mul_left _ hb
    _=2^((a.trace v).length+c r+2)*2:=Nat.mul_comm _ _
    _=2^(((a.trace v).length+c r+2)+1):=(pow_succ 2 ((a.trace v).length+c r+2)).symm
    _=2^((a.trace v).length+1+c r+2):=congrArg (fun q:ℕ=>2^q) (by omega)

theorem exhibits_right {n:ℕ} (a b:Tree n) (x y:Fin n)
    (P Q:Fin n→Fin n→Prop) [DecidableRel P] [DecidableRel Q]
    (c:Fin n→ℕ) (hExt:∀i j,P i j→Q i j)
    (hXY:∀v:Fin n→ℕ,(∀i j,Q i j→v i<v j)→¬v x<v y)
    (hM:measure (posetBank P c)≤2*measure (posetBank Q c))
    (h:ExhibitsWeight b Q c):ExhibitsWeight (.cmp x y a b) P c:=by
  obtain ⟨v,hv,hQ,r,hr,hb⟩:=h
  refine ⟨v,hv,fun i j hij=>hQ _ _ (hExt _ _ hij),r,hr,?_⟩
  have hxy:=hXY v hQ
  simp only [Tree.trace,hxy,if_false,List.length_cons]
  calc
    _≤2*measure (posetBank Q c):=hM
    _≤2*2^((b.trace v).length+c r+2):=Nat.mul_le_mul_left _ hb
    _=2^((b.trace v).length+c r+2)*2:=Nat.mul_comm _ _
    _=2^(((b.trace v).length+c r+2)+1):=(pow_succ 2 ((b.trace v).length+c r+2)).symm
    _=2^((b.trace v).length+1+c r+2):=congrArg (fun q:ℕ=>2^q) (by omega)

/-- For arbitrary initial finite posets and nonnegative champion
surcharges, an adversary produces a path on which the weighted
comparison cost dominates the initial exponentiated measure. -/
theorem weighted_second_adversary {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (c:Fin n→ℕ) (hT:rankOneCorrect t P):
    ExhibitsWeight t P c:=by
  induction t generalizing P with
  | leaf e =>
    obtain ⟨r,hR,hC,hmin⟩:=terminal_roots P hTrans hIrrefl e hT
    refine ⟨valuation P,valuation_inj P,valuation_respects P hTrans hIrrefl,r,hmin,?_⟩
    have hh:=terminal_weight (posetBank P c) r hR hC
    change measure (posetBank P c)=2^(c r+2) at hh
    simpa [Tree.trace] using le_of_eq hh
  | cmp x y a b ihA ihB =>
    have goLeft (Q:Fin n→Fin n→Prop) [DecidableRel Q]
        (hQT:∀i j l,Q i j→Q j l→Q i l) (hQI:∀i,¬Q i i)
        (hExt:∀i j,P i j→Q i j)
        (hXY:∀v:Fin n→ℕ,(∀i j,Q i j→v i<v j)→v x<v y)
        (hM:measure (posetBank P c)≤2*measure (posetBank Q c)):
        ExhibitsWeight (.cmp x y a b) P c:=by
      apply exhibits_left a b x y P Q c hExt hXY hM
      apply ihA Q hQT hQI
      intro v hv hQ
      have hr:=hT v hv (fun i j hij=>hQ _ _ (hExt _ _ hij))
      simpa [Tree.run,hXY v hQ] using hr
    have goRight (Q:Fin n→Fin n→Prop) [DecidableRel Q]
        (hQT:∀i j l,Q i j→Q j l→Q i l) (hQI:∀i,¬Q i i)
        (hExt:∀i j,P i j→Q i j)
        (hXY:∀v:Fin n→ℕ,(∀i j,Q i j→v i<v j)→¬v x<v y)
        (hM:measure (posetBank P c)≤2*measure (posetBank Q c)):
        ExhibitsWeight (.cmp x y a b) P c:=by
      apply exhibits_right a b x y P Q c hExt hXY hM
      apply ihB Q hQT hQI
      intro v hv hQ
      have hr:=hT v hv (fun i j hij=>hQ _ _ (hExt _ _ hij))
      simpa [Tree.run,hXY v hQ] using hr
    by_cases he:x=y
    · exact goRight P hTrans hIrrefl (fun _ _ h=>h) (by intro v hv;rw [he];omega) (by omega)
    by_cases hxy:P x y
    · exact goLeft P hTrans hIrrefl (fun _ _ h=>h) (fun v h=>h _ _ hxy) (by omega)
    by_cases hyx:P y x
    · exact goRight P hTrans hIrrefl (fun _ _ h=>h) (by intro v h;have hh:=h _ _ hyx;omega) (by omega)
    have left (hM:measure (posetBank P c)≤2*measure (posetBank (added P x y) c)):
        ExhibitsWeight (.cmp x y a b) P c:=
      goLeft (added P x y) (added_trans P hTrans x y he hyx)
        (added_irrefl P hTrans hIrrefl x y he hyx)
        (fun _ _ h=>Or.inl h) (fun v hv=>hv x y (Or.inr ⟨Or.inl rfl,Or.inl rfl⟩)) hM
    have right (hM:measure (posetBank P c)≤2*measure (posetBank (added P y x) c)):
        ExhibitsWeight (.cmp x y a b) P c:=
      goRight (added P y x) (added_trans P hTrans y x (Ne.symm he) hxy)
        (added_irrefl P hTrans hIrrefl y x (Ne.symm he) hxy)
        (fun _ _ h=>Or.inl h) (by intro v hv;have hh:=hv y x (Or.inr ⟨Or.inl rfl,Or.inl rfl⟩);omega) hM
    by_cases hx:pred P x=∅
    · by_cases hy:pred P y=∅
      · by_cases hle:term (posetBank P c) y≤term (posetBank P c) x
        · exact left (measure_duel P x y c hx hy he hle)
        · exact right (measure_duel P y x c hy hx (Ne.symm he) (by omega))
      · exact left (measure_nonroot P hTrans hIrrefl x y c hy)
    · exact right (measure_nonroot P hTrans hIrrefl y x c hx)

/-- Exact potential lower bound in natural-power form. A tree with
maximum cost (comparisons plus the surcharge attached to the true
minimum) at most b obeys 2^r * Σ_v 2^(d_v+c_v) ≤ 2^(b+2).
Taking binary logarithms gives the champion-weighted Floyd bound. -/
theorem weighted_second_lower {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (c:Fin n→ℕ) (b:ℕ) (hT:rankOneCorrect t P)
    (hBudget:∀v:Fin n→ℕ,Function.Injective v→(∀i j,P i j→v i<v j)→
      ∀r:Fin n,(∀j,j≠r→v r<v j)→(t.trace v).length+c r≤b):
    measure (posetBank P c)≤2^(b+2):=by
  obtain ⟨v,hv,hP,r,hr,hm⟩:=weighted_second_adversary t P hTrans hIrrefl c hT
  apply hm.trans
  apply Nat.pow_le_pow_right (by decide)
  have hb:=hBudget v hv hP r hr
  omega

#print axioms weighted_second_adversary
#print axioms weighted_second_lower
end WeightedRankTwo
