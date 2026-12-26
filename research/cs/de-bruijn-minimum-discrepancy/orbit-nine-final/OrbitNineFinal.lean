import OrbitSpecial9Sound
import OrbitEdges9Parent
import GenericReservoirFinal
import Mathlib.Tactic
namespace OrbitNineFinal
open FiveOrbitCertificate FiveCoreRows FiveRegister GenericFree GenericReservoirSafe
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000
noncomputable abbrev A:=OrbitCore9Sound.A
noncomputable abbrev T:=OrbitRows9Sound.D

theorem seed:∃x,containsB A T x=true∧Free x:=by
  let x:=rep 8 (OrbitRows9.row 9)
  have hj:9<OrbitRows9.size:=by decide
  have H0:(OrbitRows9.row 9).kind≠0:=by decide
  have H1:(OrbitRows9.row 9).kind≤25:=by decide
  refine ⟨x,?_,OrbitRows9Sound.starSafe 9 hj H0 H1⟩
  have H:=OrbitRows9Sound.hinv 9 hj
  change FiveOrbitCertificate.find T x=some 9 at H
  simp [containsB,H]

theorem row_safe (j:Nat) (hj:j<T.size):
    if (T.row j).kind=0 then ¬(F 8).SameCycle (fun _=>0) (rep 8 (T.row j))
      else if (T.row j).kind≤25 then Free (rep 8 (T.row j))
      else ∀ t,(F 8).SameCycle (rep 8 (T.row j)) t → Safe t (col (T.row j)):=by
  change if (OrbitRows9.row j).kind=0 then ¬(F 8).SameCycle (fun _=>0) (rep 8 (OrbitRows9.row j))
    else if (OrbitRows9.row j).kind≤25 then Free (rep 8 (OrbitRows9.row j))
    else ∀ t,(F 8).SameCycle (rep 8 (OrbitRows9.row j)) t → Safe t (col (OrbitRows9.row j))
  split
  · rename_i h
    exact OrbitRows9Sound.uniformSafe j hj h
  · rename_i h
    split
    · rename_i H
      exact OrbitRows9Sound.starSafe j hj h H
    · rename_i H
      exact OrbitSpecial9Sound.explicit_safe j hj (by omega)

theorem certified:∃ w:Nat→Fin 5,N2Block.IsDeBruijn 9 5 w ∧
    ∀ s L (a b:Fin 5),L≤5^9 → N2Block.occ w a s L≤N2Block.occ w b s L+9:=by
  have H:∃p,GenericAssembly.Inv GenericReservoirSafe.Safe (S A T) p (buf A T):=by
    refine assemble (n:=8) (by decide) A T OrbitRows9.total (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact core_stable OrbitCore9Sound.D
    · intro x hx;exact core_outside OrbitCore9Sound.D hx
    · intro x hx;exact core_maps OrbitCore9Sound.D hx
    · exact OrbitCore9Properties.valid_core
    · exact OrbitCore9Properties.safe_core
    · exact OrbitCore9Properties.rank_core
    · intro r _ _;exact OrbitCore9Sound.cycle r
    · exact OrbitCore9Properties.disjoint
    · exact OrbitRows9Sound.hkey
    · exact OrbitRows9Sound.hinv
    · exact OrbitRows9Sound.hRank
    · exact OrbitRows9Sound.hRanks
    · exact row_safe
    · exact OrbitRows9Sound.coverage A (core_stable OrbitCore9Sound.D) OrbitCore9Properties.coreKeys
    · exact seed
    · exact OrbitBoundary9Sound.core_boundary
    · exact OrbitBoundary9Sound.ordinary_boundary
    · exact OrbitEdges9Sound.parent
  obtain ⟨p,I⟩:=H
  obtain ⟨w,Hw,Hb⟩:=GenericReservoirFinal.terminal_implies_debruijn (n:=8) (k:=4) (by decide) (by decide) I
  exact ⟨w,Hw,fun s L a b _=>Hb s L a b⟩
end OrbitNineFinal
#print axioms OrbitNineFinal.certified
