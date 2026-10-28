import RequestProject.Vasiu.IrreducibleFiniteAffineCommonChart
import RequestProject.Vasiu.AffineSchemeRetainedFinProjectiveClosure

/-! The finite affine chart family together with its SAME produced
schematic closures and actual closed projective embeddings. No product
projective embedding is assumed or constructed here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} [IrreducibleSpace X]
variable (p : X ⟶ Spec (.of R)) [QuasiCompact p] [QuasiSeparated p]
  [LocallyOfFinitePresentation p]

theorem irreducible_exists_finite_fin_projective_chart_closures :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens)
      (n : ι → ℕ)
      (Z : ι → Scheme.{u}) (j : ∀ i, (U i).1.toScheme ⟶ Z i)
      (c : ∀ i, Z i ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin (n i))) R))
      (q : ∀ i, Z i ⟶ Spec (.of R)),
      (∀ i, ((U i).1 : Set X).Nonempty) ∧
      (⨆ i, (U i).1) = ⊤ ∧
      IsDominant (Finset.univ.inf (fun i => (U i).1)).ι ∧
      ∀ i, IsOpenImmersion (j i) ∧ IsClosedImmersion (c i) ∧ IsProper (q i) ∧
        LocallyOfFinitePresentation (q i) ∧ j i ≫ q i = (U i).1.ι ≫ p ∧
        q i = c i ≫ polynomialProjectiveSpaceToSpec (Option (Fin (n i))) R := by
  classical
  obtain ⟨ι,hι,U,hne,hcov,hdense,hprops⟩ :=
    irreducible_exists_finite_affine_common_chart_data p
  letI : Fintype ι := hι
  have H (a : ι) := by
    letI : IsAffine (U a).1.toScheme := (U a).2
    letI : LocallyOfFinitePresentation ((U a).1.ι ≫ p) := (hprops a).2.2.2
    exact affineScheme_exists_retained_fin_projective_closure ((U a).1.ι ≫ p)
  choose n i Z j c q hi hj hc hq hfp hstruct hfac hqc hjc using H
  exact ⟨ι,hι,U,n,Z,j,c,q,hne,hcov,hdense,
    fun a => ⟨hj a,hc a,hq a,hfp a,hfac a,hqc a⟩⟩

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.irreducible_exists_finite_fin_projective_chart_closures
