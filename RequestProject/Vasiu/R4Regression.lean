import RequestProject.Conditional.GoodHodgeCoverFiniteProduct

/-!
# R4 good-cover product regression

This fixture checks one concrete invariant of the finite-product Hodge-cover
constructor: its symplectic embedding remains injective because the product
context is the constructed Segre context.  It does not treat central descent or
the classical leaf theorems as proved.
-/

namespace VasiuICM

universe u

theorem finite_product_good_cover_embedding_injective
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
    Function.Injective
      (goodHodgeCover_finiteProduct T F P).goodLatticeContext.f :=
  GoodHodgeCoverData.symplecticEmbedding_injective
    (goodHodgeCover_finiteProduct T F P)

theorem finite_product_good_cover_exposes_central_extension
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
    T.IsCentralExtension
      (goodHodgeCover_finiteProduct T F P).centralExtensionMap :=
  (goodHodgeCover_finiteProduct T F P).centralExtension_spec

theorem finite_product_good_cover_lattice_is_perfect
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
  ((goodHodgeCover_finiteProduct T F P).goodLatticeContext).InducesPerfectFormOnLattice :=
  (goodHodgeCover_finiteProduct T F P).goodLatticeAtP.1

theorem finite_product_good_cover_exposes_root_adjoint_group
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
    Nonempty
      (T.AdjointGroup (goodHodgeCover_finiteProduct T F P).CoverGroup ≃* A.Group) :=
  ⟨(goodHodgeCover_finiteProduct T F P).adjointGroupIso⟩

theorem finite_product_good_cover_exposes_arithmetic_compatibilities
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
    T.ReflexField (goodHodgeCover_finiteProduct T F P).CoverDatum =
        ReflexNumberField.composite
          (T.ReflexField A.Datum)
          (T.ToricReflexField (goodHodgeCover_finiteProduct T F P).CoverDatum) ∧
      T.IsIntegralModel A.p
        (goodHodgeCover_finiteProduct T F P).IntegralModelAtP ∧
      T.IsUnramified A.p (goodHodgeCover_finiteProduct T F P).IntegralModelAtP ∧
      T.IsLevelCompatible
        (goodHodgeCover_finiteProduct T F P).hyperspecialLevel
        A.hyperspecialLevel := by
  let C := goodHodgeCover_finiteProduct T F P
  exact ⟨C.reflexFieldCompatibility, C.integralModel_spec,
    C.unramifiedAtP, C.hyperspecialCompatibility⟩

theorem simple_classical_leaf_handoff_keeps_actual_cover_data
    (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (L : SimpleClassicalLeafTheorems T A U) :
    T.IsCentralExtension
        (goodHodgeCover_leaf T A U L).centralExtensionMap ∧
      Function.Injective
        (goodHodgeCover_leaf T A U L).goodLatticeContext.f := by
  let C := goodHodgeCover_leaf T A U L
  exact ⟨C.centralExtension_spec,
    GoodHodgeCoverData.symplecticEmbedding_injective C⟩

end VasiuICM
