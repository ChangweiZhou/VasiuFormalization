import RequestProject.Vasiu.IntrinsicOriginalAbelianEtaleThreeExtension
import RequestProject.Vasiu.NativeGenericGroupIsoIntegralBasisExtension

/-! An actual marked integral DVR model of the ORIGINAL generic family.
The good model and its native three-torsion geometry are produced from the
all-finite-level bases, and its FULL integral three-marking is produced by
proper extension of the native basis cut. Exact P/Q comparison is retained. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.AbelianSchemeCore
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem intrinsicAllThreePower_exists_markedDVRModel
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom,
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of R)),
      SmoothOfRelativeDimension 1 M.hom ∧
      ∃ E : Grp.mk (M.toCommGroupSchemeOver.baseChange η).overObj ≅
          Grp.mk A.toCommGroupSchemeOver.overObj,
      ∃ U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) M.hom,
        M.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) U V ∧
        (M.toCommGroupSchemeOver.baseChange η).groupObjectIsoSection A.toCommGroupSchemeOver E (𝟙 _)
          (M.toCommGroupSchemeOver.baseChangeLiftSection η
            (schemeHomOverComp η (Category.comp_id η) U)) = P ∧
        (M.toCommGroupSchemeOver.baseChange η).groupObjectIsoSection A.toCommGroupSchemeOver E (𝟙 _)
          (M.toCommGroupSchemeOver.baseChangeLiftSection η
            (schemeHomOverComp η (Category.comp_id η) V)) = Q := by
  obtain ⟨M,hM,hfin,het,⟨E⟩⟩ := intrinsicAllThreePower_exists_etaleThreeExtension R A h2 h3 hfull
  letI := hM
  letI := hfin
  letI := het
  obtain ⟨U,V,hUV,hU,hV⟩ := CommGroupSchemeOver.genericGroupIso_exists_integral_basis
    R K M.toCommGroupSchemeOver A.toCommGroupSchemeOver E (by decide : 2 ≤ 3) P Q hb
  exact ⟨M,hM,E,U,V,hUV,hU,hV⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.intrinsicAllThreePower_exists_markedDVRModel
