import RequestProject.Vasiu.IdentityPrincipalPartsSheafCoefficients
import RequestProject.Vasiu.IdentityPrincipalPartsWholePreimage
import RequestProject.Vasiu.ModulePushforwardChartRestriction

/-! # Actual pushforward principal-parts coefficients

On a produced affine neighborhood of each base point, the actual
pushforward of the original principal-parts sheaf has exactly n base
coefficients. Restricting the inverse to the identity chart gives the
literal projection of the truncated polynomial times its divisor frame.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identity_principal_parts_pushforward_coefficients (s : Spec (CommRingCat.of R)) :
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
            ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
                (A.identityPrincipalPartsModule n), V.1)
                ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
                  (Fin n → Γ(Spec (CommRingCat.of R), V.1)),
              ∀ a : Fin n → Γ(Spec (CommRingCat.of R), V.1),
                (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op
                  (E.symm a) = Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
                  (HSMul.hSMul (α := Γ(A.carrier, U.1))
                    (β := Γ(A.identityDivisorModule n, U.1))
                    (∑ i : Fin n,
                      algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1)
                        (a i) * t ^ (i : ℕ)) η) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, H⟩ :=
    A.exists_identity_principal_parts_sheaf_coefficients s
  refine ⟨V, U, hUV, hpre, hs, t, ht, hI, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  intro n
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.carrier, U.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨η, hη, E, hE⟩ := H n
  let r := IdentityChart.pushforwardChartRestriction A.hom
    (A.identityPrincipalPartsModule n) U V hUV
  have hr : Function.Bijective r :=
    A.identityPrincipalParts_restriction_bijective V.1 U.1 hUV hpre n
  let e := LinearEquiv.ofBijective r hr
  refine ⟨η, hη, e.trans E, ?_⟩
  intro a
  change e (e.symm (E.symm a)) = _
  rw [e.apply_symm_apply]
  exact hE a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_pushforward_coefficients
