import RequestProject.Vasiu.NativeSpecStalkLocalization

/-! Source-only endpoint in the literal prime localization used by the
algebraic conormal map; the regular generator is transported from geometry. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TensorProduct nonZeroDivisors

namespace VasiuICM.ActualTensorDiagonal

variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B]

theorem exists_regular_localized_diagonal_equation
    [SmoothOfRelativeDimension 1 (baseMorphism K B)] (q : PrimeSpectrum B) :
    let p := q.comap (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom
    ∃ t ∈ nonZeroDivisors (Localization.AtPrime p.asIdeal),
      (RingHom.ker
        (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom).map
        (algebraMap (B ⊗[K] B) (Localization.AtPrime p.asIdeal)) = Ideal.span {t} := by
  let p := q.comap (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom
  let e := VasiuICM.nativeSpecStalkIso (CommRingCat.of (B ⊗[K] B)) p
  obtain ⟨τ, hτ, hI⟩ := exists_regular_diagonal_stalk_equation K B q
  refine ⟨e.symm τ, ?_, ?_⟩
  · apply mem_nonZeroDivisors_of_injective (f := e) e.injective
    simpa only [RingEquiv.apply_symm_apply] using! hτ
  · have hcomp : e.symm.toRingHom.comp (tensorToDiagonalStalk K B q).hom =
        algebraMap (B ⊗[K] B) (Localization.AtPrime p.asIdeal) := by
      apply RingHom.ext
      intro z
      apply e.injective
      change e (e.symm ((tensorToDiagonalStalk K B q).hom z)) =
        e (algebraMap (B ⊗[K] B) (Localization.AtPrime p.asIdeal) z)
      rw [e.apply_symm_apply]
      exact (VasiuICM.nativeSpecStalkIso_algebraMap
        (CommRingCat.of (B ⊗[K] B)) p z).symm
    apply_fun Ideal.map e.symm.toRingHom at hI
    rw [Ideal.map_map, hcomp, Ideal.map_span, Set.image_singleton] at hI
    exact hI

end VasiuICM.ActualTensorDiagonal

#print axioms VasiuICM.ActualTensorDiagonal.exists_regular_localized_diagonal_equation
