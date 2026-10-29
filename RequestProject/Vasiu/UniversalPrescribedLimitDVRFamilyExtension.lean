import RequestProject.Vasiu.UniversalPrescribedLimitFieldFamily
import RequestProject.Vasiu.IntrinsicOriginalAbelianAllThreePowerExtension

/-! Actual DVR extension of the original family classified by a fraction-field
point of the constructed inverse limit. The full intrinsic markings are
produced from that point and the limit projections, not new input leaves.
Units two and three and the DVR/fraction-field hypotheses are retained.
This is not extension of the point to the limit, nor a healthy regular EP. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]

theorem prescribedLimitPoint_exists_DVR_abelianExtension
    (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R)
    (h2 : IsUnit (2 : O)) (h3 : IsUnit (3 : O)) :
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of O)),
      SmoothOfRelativeDimension 1 M.hom ∧
      Nonempty (Grp.mk ((M.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap O K)))).toCommGroupSchemeOver.overObj) ≅
          Grp.mk (prescribedLimitFieldFamily R h).toCommGroupSchemeOver.overObj) := by
  letI : SmoothOfRelativeDimension 1 (prescribedLimitFieldFamily R h).hom :=
    prescribedLimitFieldFamily_relativeDimension R h
  exact (prescribedLimitFieldFamily R h).intrinsicAllThreePower_exists_abelianExtension
    O h2 h3 (prescribedLimitFieldFamily_allThreePower_basis R h)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitPoint_exists_DVR_abelianExtension
