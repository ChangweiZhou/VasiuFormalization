import RequestProject.Vasiu.ProperSurjectiveClosedFibreClopenEffectivity
import RequestProject.Vasiu.IrreducibleProperProjectiveChowModification

/-! The produced ORIGINAL projective Chow modification reduces the
irreducible proper closed-fibre clopen-effectivity problem to its projective
closed-immersion case. Projective effectivity is explicitly still a hypothesis.
No reducedness, finite-section, or formal-functions conclusion is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem irreducibleProper_closedFibre_clopen_effectivity_of_projective
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (.of R)) [IsProper p] [LocallyOfFinitePresentation p]
    (hprojective : ∀ (κ : Type) [Fintype κ] [Nonempty κ]
      (Y : Scheme.{u}) (q : Y ⟶ Spec (.of R))
      (c : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R))
      [IsClosedImmersion c],
      c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = q →
      HasClosedFibreClopenEffectivity q) :
    HasClosedFibreClopenEffectivity p := by
  obtain ⟨Y,P,π,k,pP,κ,hκ,hκne,cP,hπ,hπsurj,hk,hcP,hpP,hover,hcbase⟩ :=
    irreducible_proper_exists_projective_chow_modification p
  letI : Fintype κ := hκ
  letI : Nonempty κ := hκne
  letI : IsProper π := hπ
  letI : Surjective π := hπsurj
  letI : IsClosedImmersion k := hk
  letI : IsClosedImmersion cP := hcP
  have hc : (k ≫ cP) ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = π ≫ p := by
    rw [Category.assoc,hcbase,← hover]
  exact properSurjective_closedFibre_clopen_effectivity p π
    (hprojective κ Y (π ≫ p) (k ≫ cP) hc)

end VasiuICM
#print axioms VasiuICM.irreducibleProper_closedFibre_clopen_effectivity_of_projective
