import RequestProject.Vasiu.IntrinsicMinimalAllThreePowerGoodReduction

/-! Every original elliptic equation with actual full intrinsic bases at every
finite three-power level has a minimal good-reduction equation. The one
minimalizing change is fixed before transporting all levels. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicOriginalAllThreePower_exists_minimal_goodReduction
    (W : WeierstrassCurve K) [W.IsElliptic]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    ∃ C : VariableChange K, ∃ hmin : IsMinimal R (C • W),
      letI := hmin
      HasGoodReduction R (C • W) := by
  obtain ⟨C,hmin⟩ := WeierstrassCurve.exists_isMinimal R W
  letI := hmin
  refine ⟨C,hmin,?_⟩
  apply intrinsicMinimalAllThreePower_isGoodReduction R (C • W) h2 h3
  intro n
  obtain ⟨A,B,hAB⟩ := hfull n
  exact ⟨_,_,curveEqSectionEquiv_symm_basis W C (C • W) rfl (𝟙 _) (3^n) A B hAB⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicOriginalAllThreePower_exists_minimal_goodReduction
