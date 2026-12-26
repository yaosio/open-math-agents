import FreeHeadSmallWitness
import Mathlib.Tactic
namespace FreeHeadRunReduction
open GenericFree FreeHeadSmallWitness
variable {m:Nat}
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pair_three : ∀ a b c:Fin 5,a≠b→a≠c→b≠c→
    (a-b=2∨a-b=3)∨(a-c=2∨a-c=3)∨(b-c=2∨b-c=3):=by decide

theorem four_alternates : ∀ w:Word 4 4,runs w→¬hasPair w→
    w 0=w 2∧w 1=w 3∧(w 0-w 1=1∨w 0-w 1=4):=by
  unfold runs hasPair
  decide

theorem five_three (w:Word 5 4) (hr:runs w)
    (i j k:Fin 5) (h1:w i≠w j) (h2:w i≠w k) (h3:w j≠w k):
    ∃ b:Fin 5,Free (Fin.cons b w):=by
  apply five w hr
  rcases pair_three (w i) (w j) (w k) h1 h2 h3 with H|H|H
  · exact ⟨i,j,H⟩
  · exact ⟨i,k,H⟩
  · exact ⟨j,k,H⟩

theorem four_indices (u:Word m 4) (i₀ i₁ i₂ i₃:Fin m)
    (h0:i₀ < i₁) (h1:i₁ < i₂) (h2:i₂ < i₃)
    (d0:u i₀≠u i₁) (d1:u i₁≠u i₂) (d2:u i₂≠u i₃)
    (no:∀ b:Fin 5,¬Free (Fin.cons b u)):
    u i₀=u i₂∧u i₁=u i₃∧(u i₀-u i₁=1∨u i₀-u i₁=4):=by
  let f:Fin 4→Fin m:=![i₀,i₁,i₂,i₃]
  let w:Word 4 4:=fun i=>u (f i)
  have hf:StrictMono f:=by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> omega
  have hr:runs w:=by intro i;fin_cases i <;> simp [w,f] <;> assumption
  have H:¬hasPair w:=by
    intro H
    obtain ⟨b,Hb⟩:=four w hr H
    exact no b (head_embed_free f hf (fun _=>rfl) Hb)
  exact four_alternates w hr H

theorem five_indices (u:Word m 4) (i₀ i₁ i₂ i₃ i₄:Fin m)
    (h0:i₀ < i₁) (h1:i₁ < i₂) (h2:i₂ < i₃) (h3:i₃ < i₄)
    (d0:u i₀≠u i₁) (d1:u i₁≠u i₂) (d2:u i₂≠u i₃) (d3:u i₃≠u i₄)
    (i j k:Fin 5)
    (e1:![u i₀,u i₁,u i₂,u i₃,u i₄] i≠![u i₀,u i₁,u i₂,u i₃,u i₄] j)
    (e2:![u i₀,u i₁,u i₂,u i₃,u i₄] i≠![u i₀,u i₁,u i₂,u i₃,u i₄] k)
    (e3:![u i₀,u i₁,u i₂,u i₃,u i₄] j≠![u i₀,u i₁,u i₂,u i₃,u i₄] k):
    ∃ b:Fin 5,Free (Fin.cons b u):=by
  let f:Fin 5→Fin m:=![i₀,i₁,i₂,i₃,i₄]
  let w:Word 5 4:=![u i₀,u i₁,u i₂,u i₃,u i₄]
  have hf:StrictMono f:=by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> omega
  have hr:runs w:=by intro i;fin_cases i <;> simp [w] <;> assumption
  have he:∀ i,w i=u (f i):=by intro i;fin_cases i <;> rfl
  obtain ⟨b,Hb⟩:=five_three w hr i j k e1 e2 e3
  exact ⟨b,head_embed_free f hf he Hb⟩

/-- If a tail has four runs, and no possible head repairs it,
every tail letter is in the same adjacent pair. -/
theorem run_reduction (u:Word m 4) (i₀ i₁ i₂ i₃:Fin m)
    (h0:i₀ < i₁) (h1:i₁ < i₂) (h2:i₂ < i₃)
    (d0:u i₀≠u i₁) (d1:u i₁≠u i₂) (d2:u i₂≠u i₃)
    (no:∀ b:Fin 5,¬Free (Fin.cons b u)):
    (u i₀-u i₁=1∨u i₀-u i₁=4)∧∀ j,u j=u i₀∨u j=u i₁:=by
  obtain ⟨e0,e1,adj⟩:=four_indices u i₀ i₁ i₂ i₃ h0 h1 h2 d0 d1 d2 no
  refine ⟨adj,?_⟩
  intro j
  by_contra H;push_neg at H
  have H2:u j≠u i₂:=fun e=>H.1 (e.trans e0.symm)
  have H3:u j≠u i₃:=fun e=>H.2 (e.trans e1.symm)
  have N0:j≠i₀:=fun e=>H.1 (congrArg u e)
  have N1:j≠i₁:=fun e=>H.2 (congrArg u e)
  have N2:j≠i₂:=fun e=>H2 (congrArg u e)
  have N3:j≠i₃:=fun e=>H3 (congrArg u e)
  by_cases J0:j < i₀
  · obtain ⟨b,hb⟩:=five_indices u j i₀ i₁ i₂ i₃ J0 h0 h1 h2 H.1 d0 d1 d2 0 1 2 H.1 H.2 d0
    exact no b hb
  by_cases J1:j < i₁
  · obtain ⟨b,hb⟩:=five_indices u i₀ j i₁ i₂ i₃ (by omega) J1 h1 h2 (Ne.symm H.1) H.2 d1 d2 0 1 2 (Ne.symm H.1) d0 H.2
    exact no b hb
  by_cases J2:j < i₂
  · obtain ⟨b,hb⟩:=five_indices u i₀ i₁ j i₂ i₃ h0 (by omega) J2 h2 d0 (Ne.symm H.2) H2 d2 0 1 2 d0 (Ne.symm H.1) (Ne.symm H.2)
    exact no b hb
  by_cases J3:j < i₃
  · obtain ⟨b,hb⟩:=five_indices u i₀ i₁ i₂ j i₃ h0 h1 (by omega) J3 d0 d1 (Ne.symm H2) H3 0 1 3 d0 (Ne.symm H.1) (Ne.symm H.2)
    exact no b hb
  · obtain ⟨b,hb⟩:=five_indices u i₀ i₁ i₂ i₃ j h0 h1 h2 (by omega) d0 d1 d2 (Ne.symm H3) 0 1 4 d0 (Ne.symm H.1) (Ne.symm H.2)
    exact no b hb

end FreeHeadRunReduction
#print axioms FreeHeadRunReduction.run_reduction
