import MultipleFour
import SeedsSystem

namespace Compatible
open PathDouble IsoCore CycleEndpoint SystemBridge LatinProlong

theorem relabel_end {m:Nat} (hm:1<m) (P:System (Fin m)) (f:Fin m→Fin m)
    (hP:Cyclic m hm P.finish) (hf:Cyclic m hm f) :
    ∃ Q:System (Fin m), Q.finish=f := by
  obtain ⟨e,hE⟩:=hP
  obtain ⟨d,hD⟩:=hf
  let g:=compose (symm e) d
  refine ⟨relabel g P,?_⟩
  funext a
  rw [←d.right a]
  change g.to (P.finish (g.inv (d.to (d.inv a)))) = f (d.to (d.inv a))
  have H : g.inv (d.to (d.inv a)) = e.to (d.inv a) := by simp [g,compose,symm,d.left]
  rw [H,hE,hD]
  simp [g,compose,symm,e.left]

def IsCompatible (m:Nat) (hm:1<m) : Prop :=
  ∃ (Q:System (Fin m)) (f:Fin m→Fin m), Cyclic m hm f ∧
    Cyclic m hm (fun a=>Q.finish (f a))

theorem double_compatible {m:Nat} (hm:3≤m) (P:System (Fin m))
    (hP:Cyclic m (by omega) P.finish) (h:IsCompatible m (by omega)) :
    ∃ S:System (Fin (2*m)), Cyclic (2*m) (by omega) S.finish := by
  obtain ⟨Q,f,hf,hgf⟩:=h
  obtain ⟨P',he⟩:=relabel_end (by omega) P f hP hf
  apply doubled hm P' Q
  rw [he]
  exact hgf

theorem compatible_four {m:Nat} (hm:4≤m) (h4:m%4=0) :
    IsCompatible m (by omega) := by
  obtain ⟨f,hf,hgf⟩ := MultipleFour.compatible hm h4
  exact ⟨ZigzagSystem.build m (by omega) (by omega),f,hf,hgf⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def f6 (a:Fin 6):Fin 6 := ([4, 5, 1, 0, 2, 3] : List (Fin 6)).getD a.val 0
def cf6 (a:Fin 6):Fin 6 := ([0, 4, 2, 1, 5, 3] : List (Fin 6)).getD a.val 0
def cg6 (a:Fin 6):Fin 6 := ([0, 2, 4, 1, 3, 5] : List (Fin 6)).getD a.val 0
theorem compatible6 : IsCompatible 6 (by decide) := by
  refine ⟨SeedsSystem.esys6,f6,?_,?_⟩
  · have H:Bij cf6:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cf6 H,?_⟩
    change ∀ i, f6 (cf6 i)=cf6 (CyclicOrder.next (by decide : 1<6) i)
    decide
  · have H:Bij cg6:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cg6 H,?_⟩
    change ∀ i, SeedsSystem.eend6 (f6 (cg6 i))=cg6 (CyclicOrder.next (by decide : 1<6) i)
    decide


def f10 (a:Fin 10):Fin 10 := ([2, 9, 7, 8, 0, 3, 4, 1, 6, 5] : List (Fin 10)).getD a.val 0
def cf10 (a:Fin 10):Fin 10 := ([0, 2, 7, 1, 9, 5, 3, 8, 6, 4] : List (Fin 10)).getD a.val 0
def cg10 (a:Fin 10):Fin 10 := ([0, 8, 4, 7, 9, 3, 6, 2, 1, 5] : List (Fin 10)).getD a.val 0
theorem compatible10 : IsCompatible 10 (by decide) := by
  refine ⟨SeedsSystem.esys10,f10,?_,?_⟩
  · have H:Bij cf10:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cf10 H,?_⟩
    change ∀ i, f10 (cf10 i)=cf10 (CyclicOrder.next (by decide : 1<10) i)
    decide
  · have H:Bij cg10:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cg10 H,?_⟩
    change ∀ i, SeedsSystem.eend10 (f10 (cg10 i))=cg10 (CyclicOrder.next (by decide : 1<10) i)
    decide

end Compatible
#print axioms Compatible.compatible_four
#print axioms Compatible.compatible6
#print axioms Compatible.compatible10
#print axioms Compatible.double_compatible
