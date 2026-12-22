import RequestProject.Vasiu.IntrinsicOriginalAllThreePowerAbelianExtension
import RequestProject.Vasiu.NativeGoodReductionTorsionFiniteEtale

/-! Retain the actual three-torsion geometry of the produced native good
model before existential packaging. No étaleness of an arbitrary model is
assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicNativeAllThreePower_exists_etaleThreeExtension
    (W : WeierstrassCurve K) [W.IsElliptic]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of R)),
      SmoothOfRelativeDimension 1 M.hom ∧
      IsFinite (M.toCommGroupSchemeOver.torsion 3).hom ∧
      Etale (M.toCommGroupSchemeOver.torsion 3).hom ∧
      Nonempty (Grp.mk ((M.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
          Grp.mk (projectiveCommGroupScheme W).overObj) := by
  obtain ⟨C,hmin,hgood⟩ := intrinsicOriginalAllThreePower_exists_minimal_goodReduction R W h2 h3 hfull
  letI := hmin
  letI := hgood
  have ht := nativeGoodReductionAbelianModel_torsion_finiteEtale R (C • W) 3
    (by simpa only [Nat.cast_ofNat] using! h3)
  exact ⟨nativeGoodReductionAbelianModel R (C • W),
    nativeGoodReductionAbelianModel_relativeOne R W C,ht.1,ht.2,
    ⟨nativeGoodReductionOriginalGroupIso R W C⟩⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicNativeAllThreePower_exists_etaleThreeExtension
