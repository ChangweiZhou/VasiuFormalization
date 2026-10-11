import RequestProject.Vasiu.ChartPolynomialRestriction
import RequestProject.Vasiu.IdentityDivisorExactSequence

/-! # Literal projected chart polynomials restrict coefficientwise -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityPrincipalParts_projected_polynomial_restrict
    (U U' : A.carrier.Opens) (V V' : S.Opens)
    (hU : U' ≤ U) (hV : V' ≤ V)
    (hUV : U ≤ A.hom ⁻¹ᵁ V) (hUV' : U' ≤ A.hom ⁻¹ᵁ V')
    (n : ℕ) (a : Fin n → Γ(S, V)) (t : Γ(A.carrier, U))
    (η : Γ(A.identityDivisorModule n, U)) :
    (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hU).op
      (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U
        (HSMul.hSMul (α := Γ(A.carrier, U))
          (β := Γ(A.identityDivisorModule n, U))
          (∑ i : Fin n, (A.hom.appLE V U hUV).hom (a i) * t ^ (i : ℕ)) η)) =
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U'
        (HSMul.hSMul (α := Γ(A.carrier, U'))
          (β := Γ(A.identityDivisorModule n, U'))
          (∑ i : Fin n, (A.hom.appLE V' U' hUV').hom
            (S.presheaf.map (homOfLE hV).op (a i)) *
              (A.carrier.presheaf.map (homOfLE hU).op t) ^ (i : ℕ))
          ((A.identityDivisorModule n).presheaf.map (homOfLE hU).op η)) := by
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (A.identityPrincipalPartsProjection n)).naturality
      (homOfLE hU).op)
    (HSMul.hSMul (α := Γ(A.carrier, U))
      (β := Γ(A.identityDivisorModule n, U))
      (∑ i : Fin n, (A.hom.appLE V U hUV).hom (a i) * t ^ (i : ℕ)) η)
  change Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U'
      ((A.identityDivisorModule n).presheaf.map (homOfLE hU).op _) =
    (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hU).op
      (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U _) at hn
  rw [Scheme.Modules.map_smul,
    IdentityChart.truncatedPolynomial_restrict A.hom U U' V V' hU hV hUV hUV'] at hn
  exact hn.symm

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_projected_polynomial_restrict
