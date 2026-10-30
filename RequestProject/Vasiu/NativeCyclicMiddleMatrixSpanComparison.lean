import RequestProject.Vasiu.NativeCyclicMiddleMatrixSpanInvariant
import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! Two ACTUAL middle-matrix composites with equal explicit finite source
coefficient subgroups are canonically projection-preservingly isomorphic.
Subgroup equality is an honest intermediate arithmetic premise; no word
independence or denominator-clearing theorem is asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

theorem cyclicMiddleMatrixCompositeHom_factor_of_span_le
    (hCC : middleMatrixKernelCoefficientSpan e d N C.val ≤
      middleMatrixKernelCoefficientSpan e d N C'.val) :
    ∃! f : (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ⟶
        (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C').family.carrier,
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫ f =
        (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left := by
  apply cyclicMiddleMatrixCompositeHom_generator_descent R0 W e d N he hd hu A B hb C
  · exact cyclicMiddleMatrixCompositeHom_first_invariant R0 W e d N he hd hu A B hb C'
  · have hz : middleCyclicCoefficientSecond e (3*(d*N)) (3*N) (C.val 0 0).val (C.val 1 0).val ∈
        middleMatrixKernelCoefficientSpan e d N C.val := by
      apply AddSubgroup.subset_closure
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have h := cyclicMiddleMatrixCompositeHom_coefficientSpan_invariant
      R0 W e d N he hd hu A B hb C' _ (hCC hz)
    have heq := congrArg
      (fun a : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ (projectiveCommGroupScheme W).overObj =>
        (GrpObj.mulRight a).hom.left ≫
          (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left)
      (cyclicMiddleMatrixSourceIndexHom_second W e d N he hu A B hb C)
    exact heq.symm.trans h

theorem cyclicMiddleMatrix_exists_comparison_of_span_eq
    (hCC : middleMatrixKernelCoefficientSpan e d N C.val =
      middleMatrixKernelCoefficientSpan e d N C'.val) :
    ∃ c : (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ≅
        (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C').family.carrier,
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫ c.hom =
        (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left ∧
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left ≫ c.inv =
        (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  letI := cyclicMiddleMatrixCompositeHom_epi R0 W e d N he hd hu A B hb C
  letI := cyclicMiddleMatrixCompositeHom_epi R0 W e d N he hd hu A B hb C'
  obtain ⟨f,hf,_⟩ := cyclicMiddleMatrixCompositeHom_factor_of_span_le
    R0 W e d N he hd hu A B hb C C' hCC.le
  obtain ⟨g,hg,_⟩ := cyclicMiddleMatrixCompositeHom_factor_of_span_le
    R0 W e d N he hd hu A B hb C' C hCC.symm.le
  exact ⟨(epiMutualFactorizationIso _ _ f g hf hg).symm, hf, hg⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_factor_of_span_le
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_exists_comparison_of_span_eq
