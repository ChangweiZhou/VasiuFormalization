import RequestProject.Vasiu.AwayBelowThreeOriginalLimitLift

/-! The SAME original affine limit is the actual categorical inverse limit
of its genuine compact-open quotients indexed only by subgroups below K(3).
This is a produced IsLimit, not a supplied compact-open tower identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

def awayBelowThreeQuotientDiagram : (AwayBelowThreeCompactOpenLevel p hp)ᵒᵖ ⥤ Scheme where
  obj U := awayBelowThreeLevelScheme p hp hp5 U.unop
  map f := awayBelowThreeLevelTransition p hp hp5 (leOfHom f.unop)
  map_id U := awayBelowThreeLevelTransition_refl p hp hp5 U.unop
  map_comp f g := (awayBelowThreeLevelTransition_comp p hp hp5
    (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp] theorem awayBelowThreeQuotientDiagram_map
    {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V) :
    (awayBelowThreeQuotientDiagram p hp hp5).map (homOfLE h).op =
      awayBelowThreeLevelTransition p hp hp5 h := rfl

def awayBelowThreeOriginalLimitCone : Cone (awayBelowThreeQuotientDiagram p hp hp5) where
  pt := originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)
  π :=
    { app := fun U => awayBelowThreeLevelProjection p hp hp5 U.unop
      naturality := by
        intro U V f
        change awayBelowThreeLevelProjection p hp hp5 V.unop =
          awayBelowThreeLevelProjection p hp hp5 U.unop ≫
            awayBelowThreeLevelTransition p hp hp5 (leOfHom f.unop)
        exact (awayBelowThreeLevelTransition_projection p hp hp5 (leOfHom f.unop)).symm }

@[simp] theorem awayBelowThreeOriginalLimitCone_projection
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    (awayBelowThreeOriginalLimitCone p hp hp5).π.app (op U) =
      awayBelowThreeLevelProjection p hp hp5 U := rfl

def awayBelowThreeOriginalLimitCone_isLimit :
    IsLimit (awayBelowThreeOriginalLimitCone p hp hp5) where
  lift c := awayBelowThreeOriginalLimitLift p hp hp5
    (fun U => c.π.app (op U)) (by
      intro U V h
      simpa only [awayBelowThreeQuotientDiagram_map] using! c.w (homOfLE h).op)
  fac c U := awayBelowThreeOriginalLimitLift_projection p hp hp5
    (fun V => c.π.app (op V)) (by
      intro V W h
      simpa only [awayBelowThreeQuotientDiagram_map] using! c.w (homOfLE h).op) U.unop
  uniq c m hm := by
    apply awayBelowThreeOriginalLimitLift_unique p hp hp5
    intro U
    exact hm (op U)

end VasiuICM
#print axioms VasiuICM.awayBelowThreeQuotientDiagram
#print axioms VasiuICM.awayBelowThreeOriginalLimitCone_isLimit
