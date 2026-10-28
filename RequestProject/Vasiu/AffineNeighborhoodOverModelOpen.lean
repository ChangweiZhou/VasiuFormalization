import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.AffineScheme

/-! An actual affine neighborhood above a supplied model open, with the
literal factorization through that open. No affine or flat base map premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem exists_affine_neighborhood_over_model_open
    {S T : Scheme.{u}} (q : T ⟶ S) (t : T) (U : S.Opens)
    (ht : q t ∈ U) :
    ∃ W : T.affineOpens, t ∈ W.1 ∧
      ∃ k : W.1.toScheme ⟶ U.toScheme, k ≫ U.ι = W.1.ι ≫ q := by
  obtain ⟨W,hW,htW,hWU⟩ := exists_isAffineOpen_mem_and_subset
    (show t ∈ q ⁻¹ᵁ U from ht)
  have hr : Set.range (W.ι ≫ q) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hWU x.property
  exact ⟨⟨W,hW⟩,htW,IsOpenImmersion.lift U.ι (W.ι ≫ q) hr,
    IsOpenImmersion.lift_fac _ _ _⟩

end VasiuICM
#print axioms VasiuICM.exists_affine_neighborhood_over_model_open
