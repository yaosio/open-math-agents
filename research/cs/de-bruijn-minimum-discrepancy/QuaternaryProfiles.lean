import QuaternaryShort
namespace QuaternaryProfiles
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPattern QuaternaryPatternLocal QuaternaryPatternUnique QuaternaryShort
set_option maxHeartbeats 0

def shortProfile (xs:List (Fin 4)) (a:Fin 4):Nat :=
  (Finset.univ.filter (fun i:Fin xs.length=>xs.getD i.val 0=a)).card

theorem short_profile {n:Nat} (xs:List (Fin 4)) (hlen:xs.length≤n+1) (a:Fin 4) (ha:a≠0):
    profile (prefixD n xs) a=shortProfile xs a := by
  classical
  unfold profile shortProfile
  have H:∀ i∈(Finset.univ.filter (fun i:Fin (n+1)=>(prefixD n xs) i=a)),i.val<xs.length:=by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
    by_contra! J
    unfold prefixD at hi
    rw [getD_zero xs _ J] at hi
    exact ha hi.symm
  apply Finset.card_bij (fun i hi=>⟨i.val,H i hi⟩)
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi
  · intro i hi j hj E
    exact Fin.ext (congrArg (fun z:Fin xs.length=>z.val) E)
  · intro j hj
    refine ⟨⟨j.val,by have h:=j.isLt;omega⟩,?_,?_⟩
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      exact hj
    · rfl

theorem spine_profiles {n v:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v) :
    (profile (spineD n g v) 1,profile (spineD n g v) 2,profile (spineD n g v) 3)=
    if g=0 then (3,0,0) else if g=1 then (0,2,1) else (1,3,0) := by
  classical
  have hv:=H.1
  have hvN:v+1<n+1:=by have J:=H.2;split_ifs at J <;> omega
  let j:Fin (n+1):=⟨v,by omega⟩
  let j1:Fin (n+1):=⟨v+1,hvN⟩
  fin_cases g
  · have A:Finset.univ.filter (fun i:Fin (n+1)=>spineD n 0 v i=1)={0,1,j}:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [A_val1]
      simp only [Finset.mem_insert,Finset.mem_singleton,←Fin.val_inj]
      simp [j,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
    have B:profile (spineD n 0 v) 2=0:=spineA_profile2
    have C:profile (spineD n 0 v) 3=0:=spine_notB_profile3 (by decide)
    have hj:(0:Fin (n+1))≠j:=by
      intro E;have F:=congrArg Fin.val E;change 0=v at F;omega
    have h1j:(1:Fin (n+1))≠j:=by
      intro E;have F:=congrArg Fin.val E;change 1%(n+1)=v at F;rw [Nat.mod_eq_of_lt (by omega)] at F;omega
    have h01:(0:Fin (n+1))≠1:=by
      intro E;have F:=congrArg Fin.val E;change 0=1%(n+1) at F;rw [Nat.mod_eq_of_lt (by omega)] at F;omega
    have A':profile (spineD n 0 v) 1=3:=by unfold profile;rw [A];simp [hj,h1j,h01]
    simp [A',B,C]
  · have A:profile (spineD n 1 v) 1=0:=profile_of_all B_no1
    have B:Finset.univ.filter (fun i:Fin (n+1)=>spineD n 1 v i=2)={0,j}:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,B_val2 hv,Finset.mem_insert,Finset.mem_singleton,←Fin.val_inj]
      rfl
    have C:Finset.univ.filter (fun i:Fin (n+1)=>spineD n 1 v i=3)={j1}:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,B_val3 hv,Finset.mem_singleton,←Fin.val_inj]
      rfl
    have hj:(0:Fin (n+1))≠j:=by intro E;have F:=congrArg Fin.val E;change 0=v at F;omega
    have B':profile (spineD n 1 v) 2=2:=by unfold profile;rw [B];simp [hj]
    have C':profile (spineD n 1 v) 3=1:=by unfold profile;rw [C];simp
    simp [A,B',C']
  · have hv2:v+2<n+1:=by have J:=H.2;change v≤n-3 at J;omega
    let j2:Fin (n+1):=⟨v+2,hv2⟩
    have A:Finset.univ.filter (fun i:Fin (n+1)=>spineD n 2 v i=1)={j2}:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,C_val1 hv,Finset.mem_singleton,←Fin.val_inj]
      rfl
    have B:Finset.univ.filter (fun i:Fin (n+1)=>spineD n 2 v i=2)={0,j,j1}:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,C_val2 hv,Finset.mem_insert,Finset.mem_singleton,←Fin.val_inj]
      rfl
    have C:profile (spineD n 2 v) 3=0:=profile_of_all C_no3
    have hj:(0:Fin (n+1))≠j:=by intro E;have F:=congrArg Fin.val E;change 0=v at F;omega
    have h1j:j≠j1:=by intro E;have F:=congrArg Fin.val E;change v=v+1 at F;omega
    have h01:(0:Fin (n+1))≠j1:=by intro E;have F:=congrArg Fin.val E;change 0=v+1 at F;omega
    have A':profile (spineD n 2 v) 1=1:=by unfold profile;rw [A];simp
    have B':profile (spineD n 2 v) 2=3:=by unfold profile;rw [B];simp [hj,h1j,h01]
    simp [A',B',C]

def counts {n:Nat} (s:State n):Nat×Nat×Nat := (profile s 1,profile s 2,profile s 3)

theorem counts_rotate {n:Nat} (s:State n) (r:Nat):counts ((R n^r) s)=counts s:=by
  unfold counts
  simp only [profile_rotate]

theorem noAAA {n v:Nat} (hn:8≤n) (H:spineRange n 0 v) (i:Fin (n+1)):
    ¬(spineD n 0 v i=1∧spineD n 0 v (i+1)=1∧spineD n 0 v (i+2)=1):=by
  intro ⟨A,B,C⟩
  have J:anchor 0 (spineD n 0 v) i:=⟨A,B⟩
  rw [anchor_unique hn 0 H] at J
  subst i
  rw [A_val1] at C
  have E:(0+2:Fin (n+1)).val=2:=by rw [zero_add];change 2%(n+1)=2;exact Nat.mod_eq_of_lt (by omega)
  rw [E] at C
  have hv:=H.1
  rcases C with C|C|C <;> omega

theorem noB22 {n v:Nat} (hn:8≤n) (H:spineRange n 1 v) (i:Fin (n+1)):
    ¬(spineD n 1 v i=2∧spineD n 1 v (i+1)=2):=fun E=>B_no_pair hn H i (Or.inl E)

theorem noB32 {n v:Nat} (hn:8≤n) (H:spineRange n 1 v) (i:Fin (n+1)):
    ¬(spineD n 1 v i=3∧spineD n 1 v (i+1)=2):=fun E=>B_no_pair hn H i (Or.inr (Or.inr (Or.inl E)))

theorem noC12 {n v:Nat} (hn:8≤n) (H:spineRange n 2 v) (i:Fin (n+1)):
    ¬(spineD n 2 v i=1∧spineD n 2 v (i+1)=2):=by
  intro ⟨A,B⟩
  have hv:=H.1
  have hV:v≤n-3:=by simpa [spineRange] using H.2
  rw [C_val1 hv] at A
  rw [C_val2 hv,val1 hn,if_neg (by omega),A] at B
  rcases B with B|B|B <;> omega

end QuaternaryProfiles
#print axioms QuaternaryProfiles.spine_profiles
