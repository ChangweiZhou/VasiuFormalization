import RequestProject.Vasiu.PolynomialSegreClosedImmersion
import RequestProject.Vasiu.PolynomialSegreStructure
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-! Actual products of supplied closed projective embeddings, with the
original pullback scheme and exact coefficient-base structure retained. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}
variable {X Y : Scheme.{u}} (p : X ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of R))
variable (c : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R))
  (d : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule τ R))
variable (hc : c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R = p)
  (hd : d ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R = q)

def projectiveClosedEmbeddingProductMap : pullback p q ⟶ PolynomialProjectiveProduct σ τ R :=
  pullback.map p q (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
    (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R) c d (𝟙 _)
    ((Category.comp_id p).trans hc.symm) ((Category.comp_id q).trans hd.symm)

instance projectiveClosedEmbeddingProductMap_isClosedImmersion
    [IsClosedImmersion c] [IsClosedImmersion d] :
    IsClosedImmersion (projectiveClosedEmbeddingProductMap p q c d hc hd) := by
  exact MorphismProperty.pullback_map (P := @IsClosedImmersion)
    (inferInstance : IsClosedImmersion c) (inferInstance : IsClosedImmersion d) hc.symm hd.symm

@[reassoc] theorem projectiveClosedEmbeddingProductMap_fst :
    projectiveClosedEmbeddingProductMap p q c d hc hd ≫
      pullback.fst (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R) = pullback.fst p q ≫ c := by
  unfold projectiveClosedEmbeddingProductMap pullback.map
  exact pullback.lift_fst _ _ _

/-- The actual two-factor closed embedding, not an assumed projectivity
structure or an independently chosen product model. -/
def projectiveClosedEmbeddingProduct : pullback p q ⟶
    Proj (MvPolynomial.homogeneousSubmodule (σ × τ) R) :=
  projectiveClosedEmbeddingProductMap p q c d hc hd ≫ polynomialSegre σ τ R

instance projectiveClosedEmbeddingProduct_isClosedImmersion
    [IsClosedImmersion c] [IsClosedImmersion d] :
    IsClosedImmersion (projectiveClosedEmbeddingProduct p q c d hc hd) := by
  unfold projectiveClosedEmbeddingProduct
  infer_instance

@[reassoc] theorem projectiveClosedEmbeddingProduct_structure :
    projectiveClosedEmbeddingProduct p q c d hc hd ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec (σ × τ) R = pullback.fst p q ≫ p := by
  unfold projectiveClosedEmbeddingProduct
  rw [Category.assoc,polynomialSegre_structure,← Category.assoc,
    projectiveClosedEmbeddingProductMap_fst,Category.assoc,hc]

end VasiuICM
#print axioms VasiuICM.projectiveClosedEmbeddingProductMap_isClosedImmersion
#print axioms VasiuICM.projectiveClosedEmbeddingProduct_isClosedImmersion
#print axioms VasiuICM.projectiveClosedEmbeddingProduct_structure
