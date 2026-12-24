import IntervalLabelCount
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

theorem intervalBlocks_iff_down_min {P:SPO α} {s:α→Fin 3}:
    IntervalBlocks P s ↔ IsDownSet P (intervalSet s 0) ∧
      intervalSet s 1 ⊆ minimals P (intervalSet s 0)ᶜ := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro u v huv hv
      have hv':=mem_intervalSet.mp hv
      apply mem_intervalSet.mpr
      have h:= (h u v huv).1
      rw [hv'] at h
      omega
    · intro v hv
      have hv':=mem_intervalSet.mp hv
      apply mem_minimals.mpr
      refine ⟨?_,?_⟩
      · simp [mem_intervalSet,hv']
      · intro u hu huv
        have h0:s u≠0:=by simpa [mem_intervalSet] using hu
        have hh:=h u v huv
        rw [hv'] at hh
        omega
  · rintro ⟨hd,hm⟩ u v huv
    by_cases hv:s v=0
    · have hu:=mem_intervalSet.mp (hd u v huv (mem_intervalSet.mpr hv))
      simp [hu,hv]
    · by_cases hv1:s v=1
      · have hh:=mem_minimals.mp (hm (mem_intervalSet.mpr hv1))
        have hu:s u=0:=by
          by_contra h0
          exact hh.2 u (by simp [mem_intervalSet,h0]) huv
        simp [hu,hv1]
      · have h2:s v=2:=by omega
        rw [h2]
        constructor
        · omega
        · simp

def labelFrom (L M:Finset α):α→Fin 3 :=
  fun u=>if u∈L then 0 else if u∈M then 1 else 2

theorem labelFrom_lower (L M:Finset α):intervalSet (labelFrom L M) 0=L := by
  ext u; by_cases h:u∈L <;> by_cases hm:u∈M <;> simp [mem_intervalSet,labelFrom,h,hm]

theorem labelFrom_middle {L M:Finset α} (h:Disjoint L M):
    intervalSet (labelFrom L M) 1=M := by
  ext u
  by_cases hu:u∈L
  · have hM:u∉M:=fun hm=>Finset.disjoint_left.mp h hu hm
    simp [mem_intervalSet,labelFrom,hu,hM]
  · simp [mem_intervalSet,labelFrom,hu]

theorem labelFrom_inverse (s:α→Fin 3):
    labelFrom (intervalSet s 0) (intervalSet s 1)=s := by
  funext u
  unfold labelFrom
  simp only [mem_intervalSet]
  split
  · rename_i hu;exact hu.symm
  · rename_i hu
    split
    · rename_i hv;exact hv.symm
    · rename_i hv;omega

noncomputable def intervalLabels (P:SPO α) (l m:ℕ):Finset (α→Fin 3) := by
  classical
  exact univ.filter fun s=>IntervalBlocks P s ∧
    (intervalSet s 0).card=l ∧ (intervalSet s 1).card=m

theorem mem_intervalLabels {P:SPO α} {l m:ℕ} {s:α→Fin 3}:
    s∈intervalLabels P l m ↔ IntervalBlocks P s ∧
      (intervalSet s 0).card=l ∧ (intervalSet s 1).card=m := by
  simp [intervalLabels]

theorem intervalLabels_fiber_card (P:SPO α) {l m:ℕ} {L:Finset α}
    (hL:L∈Down P l):
    ((intervalLabels P l m).filter fun s=>intervalSet s 0=L).card=
      (minimals P Lᶜ).card.choose m := by
  classical
  rw [←Finset.card_powersetCard]
  have hDown: IsDownSet P L := (mem_Down.mp hL).1
  have hCard:L.card=l:=(mem_Down.mp hL).2
  have hDis (M:Finset α) (hM:M⊆minimals P Lᶜ):Disjoint L M:=by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    exact (Finset.mem_compl.mp (mem_minimals.mp (hM hm)).1) hx
  apply Finset.card_nbij' (fun s=>intervalSet s 1) (labelFrom L)
  · intro s hs
    obtain ⟨hs,hls⟩:=Finset.mem_filter.mp hs
    obtain ⟨hgeom,_,hms⟩:=mem_intervalLabels.mp hs
    change intervalSet s 1∈(minimals P Lᶜ).powersetCard m
    rw [Finset.mem_powersetCard,hms]
    have hm:intervalSet s 1⊆minimals P (intervalSet s 0)ᶜ:=
      (intervalBlocks_iff_down_min.mp hgeom).2
    rw [hls] at hm
    exact ⟨hm,rfl⟩
  · intro M hM
    obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hM
    have h0:=labelFrom_lower L M
    have h1:=labelFrom_middle (hDis M hsub)
    have hgeom:IntervalBlocks P (labelFrom L M):=by
      apply intervalBlocks_iff_down_min.mpr
      rw [h0,h1]
      exact ⟨hDown,hsub⟩
    exact Finset.mem_filter.mpr ⟨mem_intervalLabels.mpr ⟨hgeom,by rw [h0,hCard],by rw [h1,hcard]⟩,h0⟩
  · intro s hs
    have e:intervalSet s 0=L:=(Finset.mem_filter.mp hs).2
    rw [←e,labelFrom_inverse]
  · intro M hM
    exact labelFrom_middle (hDis M (Finset.mem_powersetCard.mp hM).1)

theorem intervalLabels_card_histogram (P:SPO α) (l m:ℕ):
    (intervalLabels P l m).card=
      ∑ L ∈ Down P l, (minimals P Lᶜ).card.choose m := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun s=>intervalSet s 0) (t:=Down P l)]
  · exact Finset.sum_congr rfl fun L hL=>intervalLabels_fiber_card P hL
  · intro s hs
    obtain ⟨hg,hl,hm⟩:=mem_intervalLabels.mp hs
    exact mem_Down.mpr ⟨(intervalBlocks_iff_down_min.mp hg).1,hl⟩

#print axioms intervalLabels_card_histogram
end LB
