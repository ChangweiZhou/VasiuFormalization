import RequestProject.Vasiu.AwayCompactOpenOriginalQuotientArithmeticSmooth

/-! The actual restricted index: compact opens contained in K(3), ordered
by refinement (reverse inclusion). No levels outside K(3) are added. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
local instance belowThreeLevelTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

def AwayBelowThreeCompactOpenLevel :=
  { U : FiniteLevel.CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) //
    U.toSubgroup ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3 }

instance awayBelowThreeLevelPreorder : Preorder (AwayBelowThreeCompactOpenLevel p hp) where
  le U V := V.val.toSubgroup ≤ U.val.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ h h' := h'.trans h

variable (hp5 : 5 ≤ p)

abbrev awayBelowThreeLevelScheme (U : AwayBelowThreeCompactOpenLevel p hp) : Scheme :=
  awayCompactOpenOriginalQuotientScheme p hp hp5 U.val U.property

def awayBelowThreeLevelProjection (U : AwayBelowThreeCompactOpenLevel p hp) :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      awayBelowThreeLevelScheme p hp hp5 U :=
  awayCompactOpenOriginalLimitQuotientMap p hp hp5 U.val U.property

theorem awayBelowThreeLevelProjection_surjective (U : AwayBelowThreeCompactOpenLevel p hp) :
    Surjective (awayBelowThreeLevelProjection p hp hp5 U) := by
  let i := awayCompactOpenOriginalQuotientIndex p hp hp5 U.val
  let π := originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i
  let q := awaySubgroupOriginalStageQuotientMap p hp hp5 U.val.toSubgroup U.property i
  letI : Surjective π :=
    (originalPrescribedDrinfeldLimitProjection_flat_surjective ((basePrime p hp).localRing) i).2
  letI : Surjective q :=
    (originalKernelSubgroupQuotientProj_finiteEtale_surjective ((basePrime p hp).localRing)
      (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
      (j := i.val) i.property (dvd_refl 3) _ _ _).2.2
  change Surjective (π ≫ q)
  infer_instance

theorem awayBelowThreeLevelProjection_hom_ext (U : AwayBelowThreeCompactOpenLevel p hp)
    {Z : Scheme} (f g : awayBelowThreeLevelScheme p hp hp5 U ⟶ Z)
    (h : awayBelowThreeLevelProjection p hp hp5 U ≫ f =
      awayBelowThreeLevelProjection p hp hp5 U ≫ g) : f = g := by
  have hu := awayCompactOpenOriginalLimit_quotient_descent p hp hp5 U.val U.property
    (awayBelowThreeLevelProjection p hp hp5 U ≫ f) (by
      intro u
      change (awayPrincipalThreeOriginalLimitAction p hp hp5
        (Subgroup.inclusion U.property u)).asIso.hom.left ≫
        (awayCompactOpenOriginalLimitQuotientMap p hp hp5 U.val U.property ≫ f) = _
      rw [← Category.assoc,awayCompactOpenOriginalLimitQuotientMap_invariant]
      rfl)
  exact hu.unique rfl h.symm

end VasiuICM
#print axioms VasiuICM.awayBelowThreeLevelProjection_surjective
#print axioms VasiuICM.awayBelowThreeLevelProjection_hom_ext
