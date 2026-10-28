import RequestProject.Vasiu.PolynomialProjectiveRenameStructure
import RequestProject.Vasiu.ProjectiveClosedImmersionGlobalSectionsFinite
import Mathlib.Data.Fintype.Card

/-! Original global sections are finite for actual closed immersions into
projective space with any finite nonempty SMALL coordinate index. The rename
scheme isomorphism is constructed, rather than assumed or silently identified. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} [Fintype σ] [Nonempty σ]
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}}

theorem finiteIndexProjectiveClosedImmersion_globalSections_finite
    (p : X ⟶ Spec (.of R))
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R)) [IsClosedImmersion i]
    (hi : i ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R = p) :
    letI := p.sectionsAlgebra ⊤; Module.Finite R Γ(X,⊤) := by
  let e := Fintype.equivFin σ
  let E := polynomialProjectiveRenameIso R e
  let k := i ≫ E.hom
  letI : IsClosedImmersion k := by dsimp only [k]; infer_instance
  have hk : k ≫ polynomialProjectiveStructure (Fintype.card σ) R = p := by
    change (i ≫ polynomialProjectiveRename R e) ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec (Fin (Fintype.card σ)) R = p
    rw [Category.assoc,polynomialProjectiveRename_structure]
    exact hi
  exact projectiveClosedImmersionGlobalSections_finite (Fintype.card σ) R p k hk
    Fintype.card_pos

end VasiuICM
#print axioms VasiuICM.finiteIndexProjectiveClosedImmersion_globalSections_finite
