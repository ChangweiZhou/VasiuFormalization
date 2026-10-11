import RequestProject.Vasiu.IdentityChartPrincipalPartsCoefficients
import RequestProject.Vasiu.IdentityPrincipalPartsWholePreimage
import RequestProject.Vasiu.ModulePushforwardChartRestriction

/-! # Actual pushforward coefficients on a specified original identity chart -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identity_principal_parts_pushforward_coefficients_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ)
    (η : Γ(A.identityDivisorModule n, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η) :
    ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
        (A.identityPrincipalPartsModule n), V.1) ≃ₗ[Γ(S, V.1)] (Fin n → Γ(S, V.1)),
      ∀ a : Fin n → Γ(S, V.1),
        (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op (E.symm a) =
          Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
            (HSMul.hSMul (α := Γ(A.carrier, U.1))
              (β := Γ(A.identityDivisorModule n, U.1))
              (∑ i : Fin n, (A.hom.appLE V.1 U.1 hUV).hom (a i) * t ^ (i : ℕ)) η) := by
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : Module Γ(S, V.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(S, V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(S, V.1) Γ(A.carrier, U.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨E, hE⟩ := A.identity_principal_parts_coefficients_on_chart
    U V hUV hpre t ht hI n η hη hcan
  let r := IdentityChart.pushforwardChartRestriction A.hom
    (A.identityPrincipalPartsModule n) U V hUV
  have hr : Function.Bijective r :=
    A.identityPrincipalParts_restriction_bijective V.1 U.1 hUV hpre n
  let e := LinearEquiv.ofBijective r hr
  refine ⟨e.trans E, ?_⟩
  intro a
  change e (e.symm (E.symm a)) = _
  rw [e.apply_symm_apply]
  exact hE a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_pushforward_coefficients_on_chart
