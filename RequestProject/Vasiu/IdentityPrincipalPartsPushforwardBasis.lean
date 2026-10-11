import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardCoefficients

/-! # Finite bases of actual principal-parts pushforward sections

One produced affine neighborhood of each base point works for every n.
Its actual pushforward section module has a basis indexed by Fin n.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identity_principal_parts_pushforward_basis (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ, Nonempty (Module.Basis (Fin n) Γ(Spec (CommRingCat.of R), V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1)) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, H⟩ :=
    A.exists_identity_principal_parts_pushforward_coefficients s
  refine ⟨V, hs, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  intro n
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.carrier, U.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨η, hη, E, hE⟩ := H n
  exact ⟨(Pi.basisFun Γ(Spec (CommRingCat.of R), V.1) (Fin n)).map E.symm⟩

theorem exists_identity_principal_parts_pushforward_finite_free
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧ ∀ n : ℕ,
      Module.Free Γ(Spec (CommRingCat.of R), V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1) ∧
      Module.Finite Γ(Spec (CommRingCat.of R), V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1) := by
  obtain ⟨V, hs, H⟩ := A.exists_identity_principal_parts_pushforward_basis s
  refine ⟨V, hs, fun n => ?_⟩
  obtain ⟨b⟩ := H n
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_pushforward_basis
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_pushforward_finite_free
