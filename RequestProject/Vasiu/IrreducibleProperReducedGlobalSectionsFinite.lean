import RequestProject.Vasiu.IrreducibleProperProjectiveChowModification
import RequestProject.Vasiu.FiniteIndexProjectiveClosedImmersionGlobalSections
import RequestProject.Vasiu.ProperSurjectiveReducedSectionsFinite

/-! Finite ORIGINAL structural global sections for a proper irreducible
reduced finitely presented scheme over a noetherian ring. The projective Chow
cover and its finite section module are produced, not supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IrreducibleSpace X] [IsReduced X]

theorem irreducibleProperReduced_globalSections_finite
    (p : X ⟶ Spec (.of R)) [IsProper p] [LocallyOfFinitePresentation p] :
    letI := p.sectionsAlgebra ⊤
    Module.Finite R Γ(X,⊤) := by
  obtain ⟨Y,P,π,k,pP,κ,hκ,hκne,cP,hπ,hπsurj,hk,hcP,hpP,hover,hcbase⟩ :=
    irreducible_proper_exists_projective_chow_modification p
  letI : Fintype κ := hκ
  letI : Nonempty κ := hκne
  letI : IsProper π := hπ
  letI : Surjective π := hπsurj
  letI : IsClosedImmersion k := hk
  letI : IsClosedImmersion cP := hcP
  have hi : (k ≫ cP) ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = π ≫ p := by
    rw [Category.assoc,hcbase,← hover]
  have hfinite : letI := (π ≫ p).sectionsAlgebra ⊤; Module.Finite R Γ(Y,⊤) :=
    finiteIndexProjectiveClosedImmersion_globalSections_finite R (π ≫ p) (k ≫ cP) hi
  exact properSurjective_reducedTarget_globalSections_finite_of_source p π hfinite

end VasiuICM
#print axioms VasiuICM.irreducibleProperReduced_globalSections_finite
