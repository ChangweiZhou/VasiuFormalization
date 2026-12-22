import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldPoints

/-! Original full intrinsic bases survive the actual minimalizing variable
change. The new sections are inverse images under the existing pointed
projective isomorphism, not arbitrary replacement markings. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem exists_variableChange_basis_with_readback
    (C : WeierstrassCurve.VariableChange K)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
        (projectiveCommGroupScheme (C • W)).hom,
      (projectiveCommGroupScheme (C • W)).IsDrinfeldBasisOver 3 (𝟙 _) P' Q' ∧
      P'.val ≫ projectiveVariableChange W C = P.val ∧
      Q'.val ≫ projectiveVariableChange W C = Q.val := by
  let e := variableChangeSectionEquiv W C (𝟙 (Spec (CommRingCat.of K)))
  refine ⟨e.symm P, e.symm Q, ?_, ?_, ?_⟩
  · apply (isDrinfeldBasisOver_projectiveVariableChange_iff W C (𝟙 _) 3 _ _).mpr
    change (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _)
      (e (e.symm P)) (e (e.symm Q))
    simpa only [Equiv.apply_symm_apply] using! hb
  · exact congrArg Subtype.val (e.apply_symm_apply P)
  · exact congrArg Subtype.val (e.apply_symm_apply Q)

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [IsFractionRing R K]

theorem exists_minimal_variableChange_full_basis
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    ∃ C : WeierstrassCurve.VariableChange K,
      WeierstrassCurve.IsMinimal R (C • W) ∧
      ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
          (projectiveCommGroupScheme (C • W)).hom,
        (projectiveCommGroupScheme (C • W)).IsDrinfeldBasisOver 3 (𝟙 _) P' Q' ∧
        P'.val ≫ projectiveVariableChange W C = P.val ∧
        Q'.val ≫ projectiveVariableChange W C = Q.val := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_isMinimal R W
  exact ⟨C, hC, exists_variableChange_basis_with_readback W C P Q hb⟩

#print axioms exists_variableChange_basis_with_readback
#print axioms exists_minimal_variableChange_full_basis
end VasiuICM.WeierstrassCubic
