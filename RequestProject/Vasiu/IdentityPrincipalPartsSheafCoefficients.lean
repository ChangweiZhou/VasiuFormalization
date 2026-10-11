import RequestProject.Vasiu.IdentityPrincipalPartsSheafSections
import RequestProject.Vasiu.IdentityPrincipalPartsCoefficients

/-! # Unique base coefficients of actual principal-parts sheaf sections

The original principal-parts sheaf has exactly n coefficients on the same
produced original identity chart. The inverse sends a coefficient tuple to
the literal sheaf projection of its truncated polynomial times the frame.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identity_principal_parts_sheaf_coefficients (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        letI := IdentityChart.coefficientAlgebra A.hom U V hUV
        ∀ n : ℕ,
          letI : Module Γ(Spec (CommRingCat.of R), V.1)
              Γ(A.identityPrincipalPartsModule n, U.1) :=
            Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1)
              Γ(A.carrier, U.1))
          letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
              Γ(A.carrier, U.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
            IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
          ∃ η : Γ(A.identityDivisorModule n, U.1),
            Scheme.Modules.IsFrameOn η U.1 ∧
            ∃ E : Γ(A.identityPrincipalPartsModule n, U.1)
                ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
                  (Fin n → Γ(Spec (CommRingCat.of R), V.1)),
              ∀ a : Fin n → Γ(Spec (CommRingCat.of R), V.1),
                E.symm a = Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
                  (HSMul.hSMul (α := Γ(A.carrier, U.1))
                    (β := Γ(A.identityDivisorModule n, U.1))
                    (∑ i : Fin n,
                      algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1)
                        (a i) * t ^ (i : ℕ)) η) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, H⟩ :=
    A.exists_identity_principal_parts_coefficients s
  refine ⟨V, U, hUV, hpre, hs, t, ht, hI, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  intro n
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.carrier, U.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      (A.identityLocalPrincipalParts n U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.carrier, U.1) (A.identityLocalPrincipalParts n U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨η, hη, E₁, hE₁⟩ := H n
  let E₀ : Γ(A.identityPrincipalPartsModule n, U.1)
      ≃ₗ[Γ(A.carrier, U.1)] A.identityLocalPrincipalParts n U.1 :=
    originalAffineFrameCokernelSectionsEquiv (A.unitToIdentityDivisor n) U η hη
  let E := (E₀.restrictScalars Γ(Spec (CommRingCat.of R), V.1)).trans E₁
  refine ⟨η, hη, E, ?_⟩
  intro a
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change E₁ (E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 _)) = a
  have he (v : Γ(A.identityDivisorModule n, U.1)) :
      E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 v) = Submodule.Quotient.mk v :=
    originalAffineFrameCokernelSectionsEquiv_projection
      (A.unitToIdentityDivisor n) U η hη v
  rw [he, ← hE₁ a]
  exact E₁.apply_symm_apply a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_sheaf_coefficients
