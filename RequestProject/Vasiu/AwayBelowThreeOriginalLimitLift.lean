import RequestProject.Vasiu.AwayOriginalPrincipalQuotientCofinalComparison

/-! Construction of a map to the SAME original limit from compatible maps to
all actual below-K(3) quotients, using the actual principal-stage comparisons. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable {Z : Scheme}
  (g : ∀ U : AwayBelowThreeCompactOpenLevel p hp, Z ⟶ awayBelowThreeLevelScheme p hp hp5 U)
  (hg : ∀ {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V),
    g V ≫ awayBelowThreeLevelTransition p hp hp5 h = g U)

def awayBelowThreeToOriginalCone : Cone (originalPrescribedDrinfeldDiagram ((basePrime p hp).localRing)) where
  pt := Z
  π :=
    { app := fun i => g (awayOriginalPrincipalCompactLevel p hp i.unop) ≫
        (awayOriginalPrincipalSelectedQuotientIso p hp i.unop hp5).hom
      naturality := by
        intro i j f
        change g (awayOriginalPrincipalCompactLevel p hp j.unop) ≫
          (awayOriginalPrincipalSelectedQuotientIso p hp j.unop hp5).hom =
            (g (awayOriginalPrincipalCompactLevel p hp i.unop) ≫
              (awayOriginalPrincipalSelectedQuotientIso p hp i.unop hp5).hom) ≫
                (originalPrescribedDrinfeldDiagram ((basePrime p hp).localRing)).map f
        have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
        rw [hf,originalPrescribedDrinfeldDiagram_map,Category.assoc,
          ← awayOriginalPrincipalSelectedQuotientIso_transition,← Category.assoc,hg]
        exact leOfHom f.unop }

def awayBelowThreeOriginalLimitLift :
    Z ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) :=
  (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).lift
    (awayBelowThreeToOriginalCone p hp hp5 g hg)

@[reassoc] theorem awayBelowThreeOriginalLimitLift_principal
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
        g (awayOriginalPrincipalCompactLevel p hp i) ≫
          (awayOriginalPrincipalSelectedQuotientIso p hp i hp5).hom :=
  (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).fac
    (awayBelowThreeToOriginalCone p hp hp5 g hg) (op i)

@[reassoc] theorem awayBelowThreeOriginalLimitLift_projection
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫
      awayBelowThreeLevelProjection p hp hp5 U = g U := by
  let i := awayCompactOpenOriginalQuotientIndex p hp hp5 U.val
  let V := awayOriginalPrincipalCompactLevel p hp i
  have hUV : U ≤ V := awayOriginalPrincipalCompactLevel_cofinal p hp hp5 U
  have hV : awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫
      awayBelowThreeLevelProjection p hp hp5 V = g V := by
    apply (cancel_mono (awayOriginalPrincipalSelectedQuotientIso p hp i hp5).hom).mp
    change (awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫
      awayBelowThreeLevelProjection p hp hp5 (awayOriginalPrincipalCompactLevel p hp i)) ≫
        (awayOriginalPrincipalSelectedQuotientIso p hp i hp5).hom =
          g (awayOriginalPrincipalCompactLevel p hp i) ≫
            (awayOriginalPrincipalSelectedQuotientIso p hp i hp5).hom
    rw [Category.assoc,awayOriginalPrincipalSelectedQuotientIso_projection,
      awayBelowThreeOriginalLimitLift_principal]
  calc
    awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫ awayBelowThreeLevelProjection p hp hp5 U =
        (awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫ awayBelowThreeLevelProjection p hp hp5 V) ≫
          awayBelowThreeLevelTransition p hp hp5 hUV := by
            rw [Category.assoc,awayBelowThreeLevelTransition_projection]
    _ = g V ≫ awayBelowThreeLevelTransition p hp hp5 hUV := by rw [hV]
    _ = g U := hg hUV

theorem awayBelowThreeOriginalLimitLift_unique
    (v : Z ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing))
    (hv : ∀ U, v ≫ awayBelowThreeLevelProjection p hp hp5 U = g U) :
    v = awayBelowThreeOriginalLimitLift p hp hp5 g hg := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).hom_ext
  intro i
  change v ≫ originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop =
    awayBelowThreeOriginalLimitLift p hp hp5 g hg ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop
  rw [awayBelowThreeOriginalLimitLift_principal,
    ← awayOriginalPrincipalSelectedQuotientIso_projection,← Category.assoc,hv]

end VasiuICM
#print axioms VasiuICM.awayBelowThreeToOriginalCone
#print axioms VasiuICM.awayBelowThreeOriginalLimitLift_projection
#print axioms VasiuICM.awayBelowThreeOriginalLimitLift_unique
