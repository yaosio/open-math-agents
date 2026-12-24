import FastTwinDifference
namespace SelectionProjection.Certificate.WideGeneral
def planeTwinBadXorAux (P width:ℕ) (tr:BitRoute):List (Fin 16)→ℕ
  | []=>0
  | z::zs=>planeDiffMaskXor (planeColumn P width z.val) width tr|||
     planeDiffMaskXor (planeRow P width z.val) width tr|||planeTwinBadXorAux P width tr zs

theorem planeTwinBadXorAux_eq (P width:ℕ) (tr:BitRoute) (zs:List (Fin 16))
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeTwinBadXorAux P width tr zs=planeTwinBadAux P width zs := by
  induction zs with
  | nil=>rfl
  | cons z zs ih=>simp [planeTwinBadXorAux,planeTwinBadAux,planeDiffMaskXor_eq _ _ _ ht,ih]

def planeDerivedTwinsXor (P F width:ℕ) (tr:BitRoute):ℕ :=
  strictNat (planeRectFast F F width tr) fun active=>
    active^^^(active&&&planeTwinBadXorAux P width tr (List.finRange 16))

theorem planeDerivedTwinsXor_eq (P F width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeDerivedTwinsXor P F width tr=planeDerivedTwins P F width := by
  simp only [planeDerivedTwinsXor,planeDerivedTwins,strictNat_eq,planeRectFast_eq _ _ _ _ ht,planeTwinBadXorAux_eq _ _ _ _ ht]


#print axioms planeDerivedTwinsXor_eq
end SelectionProjection.Certificate.WideGeneral
