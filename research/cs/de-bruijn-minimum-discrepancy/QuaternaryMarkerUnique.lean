import QuaternaryMarker
namespace QuaternaryMarkerUnique
open Equiv Equiv.Perm QuaternaryRegister QuaternaryForced QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryMarker
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def sparse {n:Nat} (s:State n) : Prop := ∀ i,s i=if i.val=1 then 2 else 0
def dense {n:Nat} (s:State n) : Prop := ∀ i,s i=if i.val=n then 0 else if i.val=n-1 then 2 else 1

theorem marker_shift_cases {n:Nat} (hn:3≤n) {s t:State n} {j k:Fin (n+1)}
    (hs:Mark s j) (ht:Mark t k) (r:Nat) (hr:r<n+1) (q:Fin 4)
    (H:t=translateQ ((F n^r) s) q) :
    s=t ∨ (sparse s∧dense t) ∨ (dense s∧sparse t) := by
  by_cases h0:r=0
  · subst r
    have Q:q=0:=by
      have K:=ht.2.1
      rw [H] at K
      simpa [translateQ,hs.2.1] using K
    left
    rw [H,Q]
    funext i
    simp [translateQ]
  · let z:Fin (n+1):=⟨r-1,by omega⟩
    have L:t (Fin.last n)=s z+1+q:=by
      rw [H,shift_at s r hr q]
      simp [show ¬n+r<n+1 by omega,show n+r-(n+1)=r-1 by omega,z]
    have K:=ht.2.1
    rw [L] at K
    let v:Fin (n+1):=⟨n-r,by omega⟩
    have E:t v=q:=by
      rw [H,shift_at s r hr q]
      simp [v,show n-r+r=n by omega]
      exact hs.2.1
    have HQ:q=1∨q=2∨q=3:=by
      by_cases J:z=j
      · rw [J,hs.2.2.1] at K
        fin_cases q <;> simp_all
      · rcases hs.2.2.2 z J with A|A <;> rw [A] at K <;> fin_cases q <;> simp_all
    rcases HQ with hq|hq|hq
    · have Z:s z=2:=by rw [hq] at K; generalize h:s z=v at K ⊢; fin_cases v <;> simp_all
      have zj:z=j:=marker_unique_pos hs Z
      have rz:2≤r:=by
        by_contra! hh
        have J:z=0:=by apply Fin.ext; change r-1=0;omega
        exact hs.1 (zj.symm.trans J)
      have prev0: ∀ i:Fin (n+1),i.val<r-1→s i=0 := by
        intro i hi
        have hne:i≠j:=by
          intro J;rw [←zj] at J
          have E:=congrArg Fin.val J;change i.val=r-1 at E;omega
        rcases hs.2.2.2 i hne with V|V
        · exact V
        · have T:t ⟨n+1-r+i.val,by omega⟩=3:=by
            rw [H,shift_prefix s r hr q i (by omega),V,hq];decide
          exact False.elim (marker_not3 ht _ T)
      have T0:t ⟨n+1-r,by omega⟩=2:=by
        rw [H,show (⟨n+1-r,by omega⟩:Fin (n+1))=⟨n+1-r+(0:Fin (n+1)).val,by simp;omega⟩ by rfl,
          shift_prefix s r hr q 0 (by change 0<r;omega),prev0 0 (by change 0<r-1;omega),hq]
        decide
      have TK:k=(⟨n+1-r,by omega⟩:Fin (n+1)):=(marker_unique_pos ht T0).symm
      have rr:r=2:=by
        by_contra! Hne
        let i:Fin (n+1):=⟨1,by omega⟩
        have T1:t ⟨n+1-r+i.val,by change n+1-r+1<n+1;omega⟩=2:=by
          rw [H,shift_prefix s r hr q i (by change 1<r;omega),prev0 i (by change 1<r-1;omega),hq];decide
        have JJ:=marker_unique_pos ht T1
        rw [TK] at JJ
        have F:=congrArg Fin.val JJ
        change n+1-r+1=n+1-r at F
        omega
      right;left
      have HS:sparse s:=by
        intro i
        by_cases I:i.val=1
        · have Ji:i=j:=by
            rw [←zj];apply Fin.ext;change i.val=r-1;omega
          rw [if_pos I,Ji,hs.2.2.1]
        · rw [if_neg I]
          by_cases H1:i.val<r-1
          · exact prev0 i H1
          · have hI:r ≤ i.val:=by omega
            have J:i≠j:=by
              intro JJ;rw [←zj] at JJ
              have E:=congrArg Fin.val JJ;change i.val=r-1 at E;omega
            rcases hs.2.2.2 i J with V|V
            · exact V
            · have T:t ⟨i.val-r,by have hi:=i.isLt;omega⟩=2:=by
                rw [H,shift_suffix s r hr q i hI,V,hq];decide
              have E:=marker_unique_pos ht T
              rw [TK] at E
              have FF:=congrArg Fin.val E
              change i.val-r=n+1-r at FF
              have hi:=i.isLt;omega
      refine ⟨HS,?_⟩
      intro i
      have hi:=i.isLt
      rw [H,shift_at s r hr q]
      by_cases A:i.val+r<n+1
      · rw [dif_pos A]
        rw [HS]
        simp only [Fin.val_mk,if_neg (show i.val+r≠1 by omega),hq,if_neg (show i.val≠n by omega),if_neg (show i.val≠n-1 by omega)]
        decide
      · rw [dif_neg A]
        have E:i.val=n∨i.val=n-1:=by omega
        rcases E with E|E
        · rw [if_pos E]
          rw [HS]
          simp only [Fin.val_mk,if_pos (show i.val+r-(n+1)=1 by omega),hq]
          decide
        · rw [if_neg (by omega),if_pos E]
          rw [HS]
          simp only [Fin.val_mk,if_neg (show i.val+r-(n+1)≠1 by omega),hq]
          decide
    · have HV:v=k:=marker_unique_pos ht (E.trans hq)
      have hrn:r<n:=by
        by_contra! hh
        have J:v=0:=by apply Fin.ext;change n-r=0;omega
        exact ht.1 (HV.symm.trans J)
      have suffix_marker:∀ i:Fin (n+1),r ≤ i.val→i.val < n →i=j:=by
        intro i hi hiN
        by_contra Hne
        have T:t ⟨i.val-r,by omega⟩=s i+q:=by rw [H,shift_suffix s r hr q i hi]
        rcases hs.2.2.2 i Hne with V|V
        · have TT:t ⟨i.val-r,by omega⟩=2:=by rw [T,V,hq];decide
          have J:=marker_unique_pos ht TT
          rw [←HV] at J
          have F:=congrArg Fin.val J
          change i.val-r=n-r at F
          omega
        · have TT:t ⟨i.val-r,by omega⟩=3:=by rw [T,V,hq];decide
          exact marker_not3 ht _ TT
      have J:(⟨r,hr⟩:Fin (n+1))=j:=suffix_marker _ (by simp) hrn
      have rr:r=n-1:=by
        by_contra! Hne
        have K:(⟨r+1,by omega⟩:Fin (n+1))=j:=suffix_marker _ (by simp) (by simp;omega)
        rw [←J] at K
        have E:=congrArg Fin.val K
        change r+1=r at E
        omega
      right;right
      have HD:dense s:=by
        intro i
        by_cases I:i.val=n
        · have J:i=Fin.last n:=Fin.ext I
          rw [J,hs.2.1];simp
        · rw [if_neg I]
          by_cases E:i.val=n-1
          · have Ji:i=j:=by rw [←J];apply Fin.ext;change i.val=r;omega
            rw [if_pos E,Ji,hs.2.2.1]
          · rw [if_neg E]
            have hne:i≠j:=by
              intro H;rw [←J] at H
              have Z:=congrArg Fin.val H;change i.val=r at Z;omega
            rcases hs.2.2.2 i hne with V|V
            · have TT:t ⟨n+1-r+i.val,by have hi:=i.isLt;omega⟩=3:=by
                rw [H,shift_prefix s r hr q i (by have hi:=i.isLt;omega),V,hq];decide
              exact False.elim (marker_not3 ht _ TT)
            · exact V
      refine ⟨HD,?_⟩
      intro i
      have hi:=i.isLt
      rw [H,shift_at s r hr q]
      by_cases A:i.val+r<n+1
      · rw [dif_pos A]
        have E:i.val=0∨i.val=1:=by omega
        rcases E with E|E
        · rw [if_neg (by omega)]
          rw [HD]
          simp only [Fin.val_mk,if_neg (show i.val+r≠n by omega),if_pos (show i.val+r=n-1 by omega),hq]
          decide
        · rw [if_pos E]
          rw [HD]
          simp only [Fin.val_mk,if_pos (show i.val+r=n by omega),hq]
          decide
      · rw [dif_neg A,if_neg (by omega)]
        rw [HD]
        simp only [Fin.val_mk,if_neg (show i.val+r-(n+1)≠n by omega),if_neg (show i.val+r-(n+1)≠n-1 by omega),hq]
        decide
    · exact False.elim (marker_not3 ht v (E.trans hq))

theorem marker_cases {n:Nat} (hn:3≤n) {s t:State n} {j k:Fin (n+1)}
    (hs:Mark s j) (ht:Mark t k) (H:(F n).SameCycle s t) :
    s=t∨(sparse s∧dense t)∨(dense s∧sparse t) := by
  obtain ⟨r,hr⟩:=H.exists_nat_pow_eq
  exact marker_shift_cases hn hs ht (r%(n+1)) (Nat.mod_lt _ (by omega)) _
    (hr.symm.trans (pow_form s r))
end QuaternaryMarkerUnique
#print axioms QuaternaryMarkerUnique.marker_cases
